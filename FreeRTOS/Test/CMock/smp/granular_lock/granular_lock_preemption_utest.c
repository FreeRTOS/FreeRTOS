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
/*! @file granular_lock_preemption_utest.c */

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

/* =============================  DEFINES  ================================== */

/* The values of tskDEFERRED_DELETION and taskTASK_SCHEDULED_TO_YIELD in
 * tasks.c. */
#define TEST_DEFERRED_DELETION          ( ( UBaseType_t ) ( 1U << 0U ) )
#define TEST_TASK_SCHEDULED_TO_YIELD    ( ( BaseType_t ) ( -2 ) )

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern List_t xTasksWaitingTermination;
extern volatile TCB_t * pxCurrentTCBs[ configNUMBER_OF_CORES ];

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The core that runs the task under test, and another core that changes its
 * preemption count. */
static BaseType_t xTaskCore = -1;
static BaseType_t xOtherCore = -1;

/* The spinlocks that portGET_SPINLOCK() took while the hook was set. */
#define TEST_MAX_RECORDED_LOCKS    16
static portSPINLOCK_TYPE * pxRecordedLocks[ TEST_MAX_RECORDED_LOCKS ];
static uint32_t ulRecordedLocks = 0;

/* ============================  Unity Fixtures  ============================ */

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    xTaskCore = -1;
    xOtherCore = -1;
    ulRecordedLocks = 0;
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

/* Creates one task per core, starts the scheduler, and finds the core of the
 * first task and another core. */
static TCB_t * prvStartOneTaskPerCore( void )
{
    uint32_t i;
    TCB_t * pxTCB;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;

    return pxTCB;
}

static void prvRecordSpinlockHook( BaseType_t xCoreID,
                                   portSPINLOCK_TYPE * pxSpinlock )
{
    ( void ) xCoreID;

    if( ulRecordedLocks < TEST_MAX_RECORDED_LOCKS )
    {
        pxRecordedLocks[ ulRecordedLocks ] = pxSpinlock;
        ulRecordedLocks++;
    }
}

static BaseType_t prvLockWasRecorded( const portSPINLOCK_TYPE * pxSpinlock )
{
    uint32_t i;
    BaseType_t xFound = pdFALSE;

    for( i = 0; i < ulRecordedLocks; i++ )
    {
        if( pxRecordedLocks[ i ] == pxSpinlock )
        {
            xFound = pdTRUE;
        }
    }

    return xFound;
}

/* Changes the preemption count of xTask by handle from the current core, and
 * checks that the task's TCB spinlock was taken and the caller's was not, and
 * that the caller's own count did not change. */
static void prvChangeCountByHandle( TaskHandle_t xTask,
                                    BaseType_t xDisable )
{
    TCB_t * pxCallerTCB = ( TCB_t * ) pxCurrentTCBs[ portGET_CORE_ID() ];

    ulRecordedLocks = 0;
    vGranularLocksSetGetSpinlockHook( prvRecordSpinlockHook );

    if( xDisable != pdFALSE )
    {
        vTaskPreemptionDisable( xTask );
    }
    else
    {
        vTaskPreemptionEnable( xTask );
    }

    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, prvLockWasRecorded( &( ( ( TCB_t * ) xTask )->xTCBSpinlock ) ) );
    TEST_ASSERT_EQUAL( pdFALSE, prvLockWasRecorded( &( pxCallerTCB->xTCBSpinlock ) ) );
    TEST_ASSERT_EQUAL( 0U, pxCallerTCB->uxPreemptionDisable );
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief Another core changes the preemption count of a running task by
 * handle. The count nests, the task keeps running on its core, and the task's
 * TCB spinlock is free after each call.
 */
void test_granular_locks_preemption_count_by_handle_running_task( void )
{
    TCB_t * pxTCB = prvStartOneTaskPerCore();

    vSetCurrentCore( xOtherCore );
    prvChangeCountByHandle( xTaskHandles[ 0 ], pdTRUE );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL( 0U, pxTCB->xTCBSpinlock.uxLockCount );

    prvChangeCountByHandle( xTaskHandles[ 0 ], pdTRUE );
    TEST_ASSERT_EQUAL( 2U, pxTCB->uxPreemptionDisable );

    prvChangeCountByHandle( xTaskHandles[ 0 ], pdFALSE );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );

    prvChangeCountByHandle( xTaskHandles[ 0 ], pdFALSE );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL( 0U, pxTCB->xTCBSpinlock.uxLockCount );

    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
}

/**
 * @brief The preemption count of a task that is ready but not running can be
 * changed by handle, and nothing is dispatched when it returns to 0.
 */
void test_granular_locks_preemption_count_by_handle_ready_task( void )
{
    TaskHandle_t xReadyTask = NULL;
    TCB_t * pxReadyTCB;

    ( void ) prvStartOneTaskPerCore();

    /* Every core runs a task of priority 1, so a new task of priority 1 waits
     * in the ready list. */
    xTaskCreate( vSmpTestTask, "Ready", configMINIMAL_STACK_SIZE, NULL, 1, &xReadyTask );
    pxReadyTCB = ( TCB_t * ) xReadyTask;
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( xReadyTask ) );

    vSetCurrentCore( xOtherCore );
    prvChangeCountByHandle( xReadyTask, pdTRUE );
    TEST_ASSERT_EQUAL( 1U, pxReadyTCB->uxPreemptionDisable );

    prvChangeCountByHandle( xReadyTask, pdFALSE );
    TEST_ASSERT_EQUAL( 0U, pxReadyTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL( 0U, pxReadyTCB->uxDeferredStateChange );
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( xReadyTask ) );
    TEST_ASSERT_EQUAL( 0U, pxReadyTCB->xTCBSpinlock.uxLockCount );
}

/**
 * @brief A task changes its own preemption count through its own handle. The
 * count nests the same way as with a NULL handle.
 */
void test_granular_locks_preemption_count_by_own_handle( void )
{
    TCB_t * pxTCB = prvStartOneTaskPerCore();

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    vTaskPreemptionDisable( NULL );
    TEST_ASSERT_EQUAL( 2U, pxTCB->uxPreemptionDisable );

    vTaskPreemptionEnable( NULL );
    vTaskPreemptionEnable( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL( 0U, pxTCB->xTCBSpinlock.uxLockCount );
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
}

/**
 * @brief A deletion of a task whose preemption another core disabled is
 * deferred, and the enable by handle dispatches it.
 */
void test_granular_locks_preemption_enable_by_handle_dispatches_deletion( void )
{
    TCB_t * pxTCB = prvStartOneTaskPerCore();

    vSetCurrentCore( xOtherCore );
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    vTaskDelete( xTaskHandles[ 0 ] );

    /* The deletion is deferred and the task still runs. */
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_DELETION );

    vTaskPreemptionEnable( xTaskHandles[ 0 ] );

    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );
}

/**
 * @brief A core that is marked to yield while its task has preemption disabled
 * gets the yield when another core enables the task's preemption by handle.
 */
void test_granular_locks_preemption_enable_by_handle_yields_marked_core( void )
{
    TaskHandle_t xReadyTask = NULL;
    TCB_t * pxTCB;
    uint32_t i;

    /* The test task at priority 2, every other core at priority 3, and a ready
     * task at priority 1 that has no core. */
    xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 2, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1U ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    xTaskCreate( vSmpTestTask, "Ready", configMINIMAL_STACK_SIZE, NULL, 1, &xReadyTask );

    vTaskStartScheduler();

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;

    vSetCurrentCore( xOtherCore );
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    vTaskPrioritySet( xTaskHandles[ 0 ], 0 );
    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxTCB->xTaskRunState );

    vTaskPreemptionEnable( xTaskHandles[ 0 ] );

    verifySmpTask( &xReadyTask, eRunning, xTaskCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
}

/**
 * @brief A task whose preemption is disabled by handle before the scheduler
 * starts runs with preemption disabled. A lower priority set by another core
 * only marks its core to yield, and the enable by handle takes the yield.
 */
void test_granular_locks_preemption_disable_by_handle_before_scheduler_start( void )
{
    TaskHandle_t xReadyTask = NULL;
    TCB_t * pxTCB;
    uint32_t i;

    /* The test task at priority 2, every other core at priority 3, and a ready
     * task at priority 1 that has no core. */
    xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 2, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1U ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    xTaskCreate( vSmpTestTask, "Ready", configMINIMAL_STACK_SIZE, NULL, 1, &xReadyTask );

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );

    vTaskStartScheduler();

    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;

    /* The task is not switched out, its core is only marked to yield. */
    vSetCurrentCore( xOtherCore );
    vTaskPrioritySet( xTaskHandles[ 0 ], 0 );
    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxTCB->xTaskRunState );

    vTaskPreemptionEnable( xTaskHandles[ 0 ] );

    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPreemptionDisable );
    verifySmpTask( &xReadyTask, eRunning, xTaskCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
}

/**
 * @brief Before the scheduler starts, the preemption count of a task given by
 * its handle nests, a suspension of the task is not deferred, and lowering the
 * count to zero requests no yield.
 */
void test_granular_locks_preemption_count_by_handle_before_scheduler_start( void )
{
    TCB_t * pxTCB;
    uint32_t i;

    xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );
    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    vTaskPreemptionEnable( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );

    vTaskSuspend( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );

    vTaskResume( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( pdFALSE, xTaskPreemptionEnableWithYieldStatus( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPreemptionDisable );

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ i ] );
    }
}
