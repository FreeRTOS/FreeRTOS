/*
 * FreeRTOS V202212.00
 * Copyright (C) 2020 Amazon.com, Inc. or its affiliates. All Rights Reserved.
 *
 * Permission is hereby granted, free of charge, to any person obtaining a copy of
 * this software and associated documentation files (the "Software"), to deal in
 * the Software without restriction, including without limitation the rights to
 * use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of
 * the Software, and to permit persons to whom the Software is furnished to do so,
 * subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be included in all
 * copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS
 * FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
 * COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
 * IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
 * CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 *
 * https://www.FreeRTOS.org
 * https://github.com/FreeRTOS
 *
 */

/* Run time stats with granular locks, and taskENTER_CRITICAL() mapped to a data
 * group of the application. The run time counters are kernel data, read in the
 * kernel critical section, also in a scheduler suspension. */

/* C runtime includes. */
#include <stdlib.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

/* Task includes */
#include "FreeRTOS.h"
#include "FreeRTOSConfig.h"
#include "timers.h"

/* Test includes. */
#include "unity.h"
#include "unity_memory.h"
#include "../global_vars.h"
#include "../smp_utest_common.h"
#include "../granular_lock_utest_common.h"

/* Mock includes. */
#include "mock_fake_assert.h"
#include "mock_fake_port.h"
#include "mock_portmacro.h"

/* ===========================  GLOBAL VARIABLES  =========================== */

/* The kernel's own locks, defined in tasks.c. */
extern TCB_t * volatile pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern portSPINLOCK_TYPE xTaskSpinlock;
extern portSPINLOCK_TYPE xISRSpinlock;

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

static uint32_t ulTasksAssertFailures = 0U;

static uint32_t ulUserCriticalEntries = 0U;

static uint32_t ulTaskSpinlockTakes = 0U;
static uint32_t ulISRSpinlockTakes = 0U;

/* While xCheckCounterReads is set, the run time counter reads and the reads
 * done while the calling core did not hold both kernel locks. */
static BaseType_t xCheckCounterReads = pdFALSE;
static uint32_t ulCounterReads = 0U;
static uint32_t ulCounterReadsWithoutKernelLocks = 0U;

static unsigned long ulRunTimeCounter = 0UL;

/* The task that vApplicationTickHook() resumes, or NULL. */
static TaskHandle_t xTaskToResume = NULL;

static portSPINLOCK_TYPE xUserTaskSpinlock = portINIT_SPINLOCK_STATIC;
static portSPINLOCK_TYPE xUserISRSpinlock = portINIT_SPINLOCK_STATIC;

/* ============================  Port callbacks  ============================ */

unsigned long ulGetRunTimeCounterValue( void )
{
    if( xCheckCounterReads == pdTRUE )
    {
        BaseType_t xCore = ( BaseType_t ) portGET_CORE_ID();

        ulCounterReads++;

        if( ( xTaskSpinlock.uxLockCount == 0U ) || ( xTaskSpinlock.xOwnerCore != xCore ) ||
            ( xISRSpinlock.uxLockCount == 0U ) || ( xISRSpinlock.xOwnerCore != xCore ) )
        {
            ulCounterReadsWithoutKernelLocks++;
        }
    }

    ulRunTimeCounter += 10UL;
    return ulRunTimeCounter;
}

void vApplicationTickHook( void )
{
    if( xTaskToResume != NULL )
    {
        ( void ) xTaskResumeFromISR( xTaskToResume );
    }
}

void vTestUserEnterCritical( void )
{
    ulUserCriticalEntries++;
    taskDATA_GROUP_ENTER_CRITICAL( &xUserTaskSpinlock, &xUserISRSpinlock );
}

void vTestUserExitCritical( void )
{
    taskDATA_GROUP_EXIT_CRITICAL( &xUserTaskSpinlock, &xUserISRSpinlock );
}

static void prvCountTasksAssertFailures( bool x,
                                         char * file,
                                         int line,
                                         int cmock_num_calls )
{
    ( void ) line;
    ( void ) cmock_num_calls;

    if( ( x == false ) && ( strstr( file, "tasks.c" ) != NULL ) )
    {
        ulTasksAssertFailures++;
    }
}

static void prvCountKernelLockTakes( BaseType_t xCoreID,
                                     portSPINLOCK_TYPE * pxSpinlock )
{
    ( void ) xCoreID;

    if( pxSpinlock == &xTaskSpinlock )
    {
        ulTaskSpinlockTakes++;
    }
    else if( pxSpinlock == &xISRSpinlock )
    {
        ulISRSpinlockTakes++;
    }
}

/* ============================  Unity Fixtures  ============================ */

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    vFakeAssert_StubWithCallback( prvCountTasksAssertFailures );
    vFakePortAssertIfInterruptPriorityInvalid_Ignore();
    ulTasksAssertFailures = 0U;
    ulUserCriticalEntries = 0U;
    ulRunTimeCounter = 0UL;
    ulTaskSpinlockTakes = 0U;
    ulISRSpinlockTakes = 0U;
    xCheckCounterReads = pdFALSE;
    ulCounterReads = 0U;
    ulCounterReadsWithoutKernelLocks = 0U;
    xTaskToResume = NULL;
}

/*! called after each testcase */
void tearDown( void )
{
    granularLocksTearDown();
}

/*! called at the beginning of the whole suite */
void suiteSetUp()
{
}

/*! called at the end of the whole suite */
int suiteTearDown( int numFailures )
{
    return numFailures;
}

/* ===========================  Helper functions  =========================== */

/* Starts the scheduler with one task on every core and returns the core of
 * the first task. */
static BaseType_t prvStart( void )
{
    uint32_t i;
    BaseType_t xCore;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCore >= 0 ) && ( xCore < configNUMBER_OF_CORES ) );
    ulTasksAssertFailures = 0U;
    ulUserCriticalEntries = 0U;

    return xCore;
}

/* ==============================  Test Cases  ============================== */

/* Reads the status of a task as uxTaskGetSystemState() does, without the free
 * stack space, as the fake port leaves every stack byte at the fill value. */
static void prvGetTaskInfo( TaskHandle_t xTask,
                            eTaskState eState,
                            void * pvCallbackContext )
{
    TaskStatus_t xTaskStatus;

    vTaskGetInfo( xTask, &xTaskStatus, pdFALSE, eState );
    ( *( UBaseType_t * ) pvCallbackContext )++;
}

/**
 * @brief vTaskGetInfo() reads the run time counter of every task in the
 * scheduler suspension of uxTaskCallForEachTask() without an assert.
 */
void test_granular_locks_run_time_stats_task_info_in_suspension( void )
{
    configRUN_TIME_COUNTER_TYPE ulTotalRunTime = 0;
    UBaseType_t uxCalls = 0;
    UBaseType_t uxTasks;
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    uxTasks = uxTaskCallForEachTask( prvGetTaskInfo, &uxCalls, &ulTotalRunTime );

    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
    TEST_ASSERT_EQUAL( uxTaskGetNumberOfTasks(), uxTasks );
    TEST_ASSERT_EQUAL( uxTasks, uxCalls );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulUserCriticalEntries );
}

/**
 * @brief ulTaskGetIdleRunTimeCounter() in a scheduler suspension does not
 * assert.
 */
void test_granular_locks_run_time_stats_idle_counter_in_suspension( void )
{
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    ( void ) ulTaskGetIdleRunTimeCounter();
    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
    ( void ) xTaskResumeAll();
}

/**
 * @brief ulTaskGetRunTimeCounter() of a running task reads the run time
 * counter while the calling core holds both kernel locks, which the context
 * switch takes, and leaves the data group of the application free.
 */
void test_granular_locks_run_time_counter_takes_kernel_locks( void )
{
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    vGranularLocksSetGetSpinlockHook( prvCountKernelLockTakes );
    xCheckCounterReads = pdTRUE;
    ( void ) ulTaskGetRunTimeCounter( xTaskHandles[ 0 ] );
    xCheckCounterReads = pdFALSE;
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_GREATER_OR_EQUAL_UINT32( 1U, ulTaskSpinlockTakes );
    TEST_ASSERT_GREATER_OR_EQUAL_UINT32( 1U, ulISRSpinlockTakes );
    TEST_ASSERT_EQUAL_UINT32( 1U, ulCounterReads );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulCounterReadsWithoutKernelLocks );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulUserCriticalEntries );
    TEST_ASSERT_EQUAL_UINT32( 0U, xTaskSpinlock.uxLockCount );
    TEST_ASSERT_EQUAL_UINT32( 0U, xISRSpinlock.uxLockCount );
}

/* Starts the scheduler with a task of priority 1 on one core and tasks of
 * priority 3 on the others, except the core that runs the timer task. Creates a
 * suspended task of priority 2, which can only preempt the first task, and
 * returns the core of the first task. */
static BaseType_t prvStartWithSuspendedTask( TaskHandle_t * pxSuspendedTask )
{
    uint32_t i;
    BaseType_t xCore;

    xTaskCreate( vSmpTestTask, "Low", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1 ); i++ )
    {
        xTaskCreate( vSmpTestTask, "High", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    xTaskCreate( vSmpTestTask, "Suspended", configMINIMAL_STACK_SIZE, NULL, 2, pxSuspendedTask );
    vTaskSuspend( *pxSuspendedTask );
    vTaskStartScheduler();

    xCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCore >= 0 ) && ( xCore < configNUMBER_OF_CORES ) );

    return xCore;
}

/**
 * @brief xTaskIncrementTick() requests a context switch for a task that the
 * tick hook readies and that preempts the task of the calling core.
 */
void test_granular_locks_tick_hook_readies_higher_priority_task( void )
{
    TaskHandle_t xSuspendedTask = NULL;
    BaseType_t xCore = prvStartWithSuspendedTask( &xSuspendedTask );

    vSetCurrentCore( xCore );
    TEST_ASSERT_EQUAL( pdFALSE, xTaskIncrementTick() );

    xTaskToResume = xSuspendedTask;
    TEST_ASSERT_EQUAL( pdTRUE, xTaskIncrementTick() );
}

/**
 * @brief xTaskIncrementTick() requests no context switch while the scheduler is
 * suspended, also when the tick hook readies a higher priority task.
 */
void test_granular_locks_tick_hook_readies_task_in_suspension( void )
{
    TaskHandle_t xSuspendedTask = NULL;
    BaseType_t xCore = prvStartWithSuspendedTask( &xSuspendedTask );

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    xTaskToResume = xSuspendedTask;
    TEST_ASSERT_EQUAL( pdFALSE, xTaskIncrementTick() );
    xTaskToResume = NULL;
    ( void ) xTaskResumeAll();

    TEST_ASSERT_EQUAL_PTR( xSuspendedTask, pxCurrentTCBs[ xCore ] );
}
