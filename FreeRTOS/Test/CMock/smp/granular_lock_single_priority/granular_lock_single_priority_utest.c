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
/*! @file granular_lock_single_priority_utest.c */

/*
 * Granular lock tests with configRUN_MULTIPLE_PRIORITIES 0. When a task of a
 * higher priority becomes ready, every core that runs a task of a lower
 * priority is asked to yield. A core whose task has preemption disabled is
 * then marked to yield without a cross-core interrupt, and the yield is due
 * when the task enables preemption. The task of the higher priority runs on
 * the first core that yields, so the tests check that no core runs a task of
 * the lower priority afterwards, not which core it runs on.
 *
 * A mark that arrives before a data group lock or critical section is taken
 * makes the entry yield before the operation. That is the run state loop at
 * the entry, which CMock cannot model after the task switch. The covg_ tests
 * of the granular_lock group and the target stress test cover it.
 */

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

/* The value of taskTASK_SCHEDULED_TO_YIELD in tasks.c. */
#define TEST_TASK_SCHEDULED_TO_YIELD    ( ( BaseType_t ) ( -2 ) )

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern TCB_t * volatile pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern uint32_t xPortCriticalNestingCount[ configNUMBER_OF_CORES ];

extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The number of loop passes after which a loop that does not end is stopped. */
#define TEST_LOOP_BOUND    100U

static TCB_t * pxMarkedTCB = NULL;
static BaseType_t xMarkedCore = -1;
static BaseType_t xInEntry = pdFALSE;
static uint32_t ulLoopPasses = 0U;
static BaseType_t xLoopBoundHit = pdFALSE;
static BaseType_t xYieldInEntry = pdFALSE;
static uint32_t ulTCBLockCountAtYield = 0xFFU;
static uint32_t ulNestingAtYield = 0xFFU;

/* ============================  Unity Fixtures  ============================ */

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    pxMarkedTCB = NULL;
    xMarkedCore = -1;
    xInEntry = pdFALSE;
    ulLoopPasses = 0U;
    xLoopBoundHit = pdFALSE;
    xYieldInEntry = pdFALSE;
    ulTCBLockCountAtYield = 0xFFU;
    ulNestingAtYield = 0xFFU;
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

/* Creates one task of priority 1 per core and starts the scheduler. Moves a
 * task that runs on a core other than core 0 to xTaskHandles[ 0 ] and returns
 * its core, so that the core under test is not the core that started the
 * scheduler. */
static BaseType_t prvStart( void )
{
    uint32_t i;
    BaseType_t xCore = -1;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    /* A port starts the first task with interrupts enabled. The CMock port
     * leaves core 0 with interrupts disabled, so enable them as the start of
     * the first task does, which also performs the core yields pending for
     * core 0. */
    vSetCurrentCore( 0 );
    portENABLE_INTERRUPTS();

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        const BaseType_t xRunState = ( ( TCB_t * ) xTaskHandles[ i ] )->xTaskRunState;

        if( ( xRunState > 0 ) && ( xRunState < configNUMBER_OF_CORES ) )
        {
            TaskHandle_t xTask = xTaskHandles[ i ];

            xTaskHandles[ i ] = xTaskHandles[ 0 ];
            xTaskHandles[ 0 ] = xTask;
            xCore = xRunState;
            break;
        }
    }

    TEST_ASSERT_TRUE( xCore > 0 );

    return xCore;
}

/* The task under test no longer runs on its core: it was switched out, not
 * only marked to yield. */
static void prvAssertSwitchedOut( BaseType_t xCore )
{
    TEST_ASSERT_NOT_EQUAL( ( TCB_t * ) xTaskHandles[ 0 ], ( TCB_t * ) pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState );
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( xTaskHandles[ 0 ] ) );
}

/* With a single priority, no core runs a task of a priority between the idle
 * priority and uxHighest while a task of priority uxHighest runs. */
static void prvAssertNoLowerPriorityTaskRuns( UBaseType_t uxHighest )
{
    BaseType_t xCore;

    for( xCore = 0; xCore < configNUMBER_OF_CORES; xCore++ )
    {
        const UBaseType_t uxPriority = ( ( TCB_t * ) pxCurrentTCBs[ xCore ] )->uxPriority;

        TEST_ASSERT_TRUE( ( uxPriority == tskIDLE_PRIORITY ) || ( uxPriority == uxHighest ) );
    }
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief A task that has preemption disabled and already has a yield pending
 * is switched out for a task of a higher priority, which became ready in
 * between, when it enables preemption.
 */
void test_granular_locks_single_priority_core_with_pending_yield_switches_at_enable( void )
{
    TaskHandle_t xHigher = NULL;
    BaseType_t xCore = prvStart();
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    vSetCurrentCore( xCore );
    vTaskPreemptionDisable( NULL );

    /* A yield of the core is already pending. */
    vTaskYieldWithinAPI();
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xCore ] );
    TEST_ASSERT_EQUAL( xCore, pxTCB->xTaskRunState );

    vSetCurrentCore( ( xCore + 1 ) % configNUMBER_OF_CORES );
    xTaskCreate( vSmpTestTask, "Higher", configMINIMAL_STACK_SIZE, NULL, 2, &xHigher );

    /* The yield is still pending, and the task still runs. */
    TEST_ASSERT_EQUAL( pxTCB, ( TCB_t * ) pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xCore ] );

    vSetCurrentCore( xCore );
    vTaskPreemptionEnable( NULL );

    prvAssertSwitchedOut( xCore );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xHigher ) );
    prvAssertNoLowerPriorityTaskRuns( 2 );
}

/**
 * @brief A task that is marked to yield while it holds a data group lock
 * yields when it unlocks the data group.
 */
void test_granular_locks_single_priority_marked_task_yields_at_unlock( void )
{
    static portSPINLOCK_TYPE xDataGroupTaskSpinlock = portINIT_SPINLOCK_STATIC;
    TaskHandle_t xHigher = NULL;
    BaseType_t xCore = prvStart();
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    xDataGroupTaskSpinlock.uxLockCount = 0;

    vSetCurrentCore( xCore );
    taskDATA_GROUP_LOCK( &xDataGroupTaskSpinlock );

    vSetCurrentCore( ( xCore + 1 ) % configNUMBER_OF_CORES );
    xTaskCreate( vSmpTestTask, "Higher", configMINIMAL_STACK_SIZE, NULL, 2, &xHigher );
    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxTCB->xTaskRunState );

    vSetCurrentCore( xCore );
    ( void ) taskDATA_GROUP_UNLOCK( &xDataGroupTaskSpinlock );

    TEST_ASSERT_EQUAL( 0U, xDataGroupTaskSpinlock.uxLockCount );
    prvAssertSwitchedOut( xCore );
}

/**
 * @brief A core that is marked to yield while its task has preemption disabled
 * gets the cross-core yield when another core enables the task's preemption by
 * handle.
 */
void test_granular_locks_single_priority_marked_core_yields_on_enable_by_handle( void )
{
    TaskHandle_t xHigher = NULL;
    BaseType_t xCore = prvStart();
    BaseType_t xOtherCore = ( xCore + 1 ) % configNUMBER_OF_CORES;
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    vSetCurrentCore( xOtherCore );
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    xTaskCreate( vSmpTestTask, "Higher", configMINIMAL_STACK_SIZE, NULL, 2, &xHigher );
    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxTCB->xTaskRunState );

    vTaskPreemptionEnable( xTaskHandles[ 0 ] );

    prvAssertSwitchedOut( xCore );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xHigher ) );
    prvAssertNoLowerPriorityTaskRuns( 2 );
}

/* ==================  Own core mark from an interrupt  ===================== */

/* Starts the scheduler like prvStart() with a task of priority 2 that is
 * suspended before the start, and resumes that task from an interrupt on the
 * core of the task under test without yielding. Returns that core. */
static BaseType_t prvStartAndMarkFromOwnCoreInterrupt( TaskHandle_t * pxHigher )
{
    BaseType_t xCore;

    xTaskCreate( vSmpTestTask, "Higher", configMINIMAL_STACK_SIZE, NULL, 2, pxHigher );
    vTaskSuspend( *pxHigher );

    xCore = prvStart();
    pxMarkedTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xMarkedCore = xCore;

    vFakePortAssertIfInterruptPriorityInvalid_Ignore();
    vSetCurrentCore( xCore );
    ( void ) xTaskResumeFromISR( *pxHigher );

    /* Marked to yield with the yield pended, and still running. */
    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxMarkedTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xCore ] );
    TEST_ASSERT_EQUAL( pxMarkedTCB, ( TCB_t * ) pxCurrentTCBs[ xCore ] );

    return xCore;
}

/* Counts a pass of the loop that the marked task runs, and stops a loop that
 * does not end after TEST_LOOP_BOUND passes. */
static void prvCountLoopPass( void )
{
    if( ( xInEntry != pdFALSE ) &&
        ( portGET_CORE_ID() == xMarkedCore ) &&
        ( pxMarkedTCB->xTaskRunState == TEST_TASK_SCHEDULED_TO_YIELD ) )
    {
        ulLoopPasses++;

        if( ulLoopPasses >= TEST_LOOP_BOUND )
        {
            xLoopBoundHit = pdTRUE;
            pxMarkedTCB->xTaskRunState = xMarkedCore;
        }
    }
}

/* Records the first yield inside the entry and stands for the switch: when the
 * task runs again its run state is its core and the pended yield is done. */
static void prvYieldInEntry( int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( ( xInEntry != pdFALSE ) && ( portGET_CORE_ID() == xMarkedCore ) )
    {
        if( xYieldInEntry == pdFALSE )
        {
            xYieldInEntry = pdTRUE;
            ulTCBLockCountAtYield = pxMarkedTCB->xTCBSpinlock.uxLockCount;
            ulNestingAtYield = xPortCriticalNestingCount[ xMarkedCore ];
        }

        pxMarkedTCB->xTaskRunState = xMarkedCore;
        xYieldPendings[ xMarkedCore ] = pdFALSE;
    }
}

/**
 * @brief A task that its own core marked to yield from an interrupt, with no
 * yield interrupt pending, yields in the TCB critical section loop of
 * vTaskPreemptionDisable( NULL ) with its TCB spinlock released.
 */
void test_granular_locks_single_priority_own_core_mark_yields_at_preemption_disable( void )
{
    TaskHandle_t xHigher = NULL;

    ( void ) prvStartAndMarkFromOwnCoreInterrupt( &xHigher );

    vFakePortYield_Stub( prvYieldInEntry );
    vGranularLocksSetEnableInterruptsHook( prvCountLoopPass );

    xInEntry = pdTRUE;
    vTaskPreemptionDisable( NULL );
    xInEntry = pdFALSE;

    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_FALSE_MESSAGE( xLoopBoundHit, "The run state loop did not end" );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldInEntry );
    TEST_ASSERT_EQUAL( 0U, ulTCBLockCountAtYield );
    TEST_ASSERT_EQUAL( 0U, ulNestingAtYield );
    TEST_ASSERT_EQUAL( 1U, ulLoopPasses );

    vTaskPreemptionEnable( NULL );
}

/**
 * @brief A task that its own core marked to yield from an interrupt is switched
 * out at the tick of another core, without entering the kernel again.
 */
void test_granular_locks_single_priority_own_core_mark_switched_at_tick( void )
{
    TaskHandle_t xHigher = NULL;
    BaseType_t xCore = prvStartAndMarkFromOwnCoreInterrupt( &xHigher );

    vSetCurrentCore( ( xCore + 1 ) % configNUMBER_OF_CORES );
    ( void ) xTaskIncrementTick();

    prvAssertSwitchedOut( xCore );
    prvAssertNoLowerPriorityTaskRuns( 2 );
}

/* ==============  Wake by timeout or abort and the event list  ============= */

static List_t xWakeEventList;
static uint32_t ulWakeYieldRequests = 0U;
static uint32_t ulWakeYieldRequestsAfterRemoval = 0U;

/* Records whether the woken task was still on the event list when a core was
 * asked to yield for it. */
static void prvRecordEventListAtYieldCore( BaseType_t xCoreID )
{
    ( void ) xCoreID;

    ulWakeYieldRequests++;

    if( listLIST_IS_EMPTY( &xWakeEventList ) != pdFALSE )
    {
        ulWakeYieldRequestsAfterRemoval++;
    }
}

/* Starts the scheduler with a task of priority 1 on every core. Blocks the
 * task of core 0 on xWakeEventList with the given timeout, as a queue receive
 * does, and raises its priority to 2 while it is blocked. Every other core then
 * runs a task of a lower priority than the blocked task. Returns that task. */
static TaskHandle_t prvBlockTaskOfCore0( TickType_t xTicksToWait )
{
    static portSPINLOCK_TYPE xDataGroupTaskSpinlock = portINIT_SPINLOCK_STATIC;
    TaskHandle_t xWaiter = NULL;
    BaseType_t xAlreadyYielded;
    uint32_t i;

    vListInitialise( &xWakeEventList );
    xDataGroupTaskSpinlock.uxLockCount = 0;
    ulWakeYieldRequests = 0U;
    ulWakeYieldRequestsAfterRemoval = 0U;

    ( void ) prvStart();

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        if( ( ( TCB_t * ) xTaskHandles[ i ] )->xTaskRunState == 0 )
        {
            xWaiter = xTaskHandles[ i ];
        }
    }

    TEST_ASSERT_NOT_NULL( xWaiter );

    vSetCurrentCore( 0 );
    taskDATA_GROUP_LOCK( &xDataGroupTaskSpinlock );
    vTaskPlaceOnEventList( &xWakeEventList, xTicksToWait );
    xAlreadyYielded = taskDATA_GROUP_UNLOCK( &xDataGroupTaskSpinlock );
    vFakePortYieldWithinAPI_Stub( vFakePortYieldStubCallback );

    if( xAlreadyYielded == pdFALSE )
    {
        portYIELD_WITHIN_API();
    }

    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xWaiter ) );

    vTaskPrioritySet( xWaiter, 2 );

    return xWaiter;
}

/* The cores were asked to yield for the woken task while it was still on the
 * event list, and it is no longer on the list. */
static void prvAssertYieldsBeforeEventListRemoval( TaskHandle_t xWaiter )
{
    TEST_ASSERT_TRUE( ulWakeYieldRequests > 0U );
    TEST_ASSERT_EQUAL_MESSAGE( 0U, ulWakeYieldRequestsAfterRemoval,
                               "A core was asked to yield after the woken task had left the event list" );
    TEST_ASSERT_TRUE( listLIST_IS_EMPTY( &xWakeEventList ) );
    TEST_ASSERT_NOT_EQUAL( eBlocked, eTaskGetState( xWaiter ) );
    prvAssertNoLowerPriorityTaskRuns( 2 );
}

/**
 * @brief The tick asks the cores that run a task of a lower priority to yield
 * before it removes the task that it wakes by timeout from the event list.
 *
 * A task on another core checks the event list under the lock of its object
 * only. If it finds the list empty, it wakes nothing and yields nothing, so its
 * core must have been asked to yield by then.
 */
void test_granular_locks_single_priority_tick_wake_yields_before_event_list_removal( void )
{
    TaskHandle_t xWaiter = prvBlockTaskOfCore0( 1 );

    vGranularLocksSetYieldCoreHook( prvRecordEventListAtYieldCore );
    ( void ) xTaskIncrementTick();
    vGranularLocksSetYieldCoreHook( NULL );

    TEST_ASSERT_EQUAL( configNUMBER_OF_CORES - 1, ulWakeYieldRequests );
    prvAssertYieldsBeforeEventListRemoval( xWaiter );
}

/**
 * @brief xTaskAbortDelay() asks the cores that run a task of a lower priority
 * to yield before it removes the task from the event list.
 */
void test_granular_locks_single_priority_abort_delay_yields_before_event_list_removal( void )
{
    TaskHandle_t xWaiter = prvBlockTaskOfCore0( 10 );

    vGranularLocksSetYieldCoreHook( prvRecordEventListAtYieldCore );
    TEST_ASSERT_EQUAL( pdPASS, xTaskAbortDelay( xWaiter ) );
    vGranularLocksSetYieldCoreHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, ( ( TCB_t * ) xWaiter )->ucDelayAborted );
    prvAssertYieldsBeforeEventListRemoval( xWaiter );
}
