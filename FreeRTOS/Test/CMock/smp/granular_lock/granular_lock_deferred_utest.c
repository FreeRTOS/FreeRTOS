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
/*! @file granular_lock_deferred_utest.c */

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

/* The value of tskDEFERRED_SUSPENSION in tasks.c. */
#define TEST_DEFERRED_SUSPENSION        ( ( UBaseType_t ) ( 1U << 1U ) )

/* The value of taskTASK_SCHEDULED_TO_YIELD in tasks.c. */
#define TEST_TASK_SCHEDULED_TO_YIELD    ( ( BaseType_t ) ( -2 ) )


/* ===========================  EXTERN FUNCTIONS  =========================== */

/* The yield callback of smp_utest_common.c: a context switch on the current
 * core. */
extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern List_t xTasksWaitingTermination;
extern List_t pxReadyTasksLists[ configMAX_PRIORITIES ];
extern portSPINLOCK_TYPE xTaskSpinlock;
extern portSPINLOCK_TYPE xISRSpinlock;

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The core that runs the task under test, and another core that changes its
 * state. */
static BaseType_t xTaskCore = -1;
static BaseType_t xOtherCore = -1;

/* The task that the hook acts on, the core that the hook runs on, and what
 * the hook does. */
typedef enum
{
    HOOK_RESUME,
    HOOK_RESUME_FROM_ISR,
    HOOK_DELETE
} eHookAction_t;

static TaskHandle_t xHookTask = NULL;
static BaseType_t xHookCore = 0;
static eHookAction_t eHookAction = HOOK_RESUME;
static BaseType_t xHookCalled = pdFALSE;
static BaseType_t xHookReturn = pdFALSE;

/* ============================  Unity Fixtures  ============================ */

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    xHookTask = NULL;
    xHookCore = 0;
    eHookAction = HOOK_RESUME;
    xHookCalled = pdFALSE;
    xHookReturn = pdFALSE;
    xTaskCore = -1;
    xOtherCore = -1;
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

/* Runs eHookAction for xHookTask on xHookCore once, at the first interrupt
 * disable after xHookTask enabled preemption with a deferred suspension still
 * recorded. That is the start of the dispatch of the deferred suspension. */
static void prvResumeFromOtherCoreHook( void )
{
    TCB_t * pxTCB = ( TCB_t * ) xHookTask;

    if( ( xHookCalled == pdFALSE ) &&
        ( pxTCB->uxPreemptionDisable == 0U ) &&
        ( ( pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION ) != 0U ) )
    {
        BaseType_t xCallingCore = ( BaseType_t ) portGET_CORE_ID();

        xHookCalled = pdTRUE;
        vSetCurrentCore( xHookCore );

        switch( eHookAction )
        {
            case HOOK_RESUME:
                vTaskResume( xHookTask );
                break;

            case HOOK_RESUME_FROM_ISR:
                xHookReturn = xTaskResumeFromISR( xHookTask );
                break;

            case HOOK_DELETE:
                vTaskDelete( xHookTask );
                break;
        }

        vSetCurrentCore( xCallingCore );
    }
}

/* Creates one task per core and starts the scheduler. The first task then
 * disables its own preemption, and another core suspends it, which is
 * deferred. */
static TaskHandle_t prvStartWithDeferredSuspension( void )
{
    uint32_t i;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xTaskCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;
    xHookCore = ( xTaskCore + 2 ) % configNUMBER_OF_CORES;

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionDisable( NULL );

    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTaskHandles[ 0 ] );

    /* The suspension is deferred while the task runs with preemption disabled. */
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
    TEST_ASSERT_NOT_EQUAL( 0U, ( ( TCB_t * ) xTaskHandles[ 0 ] )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    return xTaskHandles[ 0 ];
}

/* Counts the interrupt disables, which the TCB critical section uses and the
 * preemption count fast path does not. */
static uint32_t ulDisableInterruptsCount = 0;

static void prvCountDisableInterruptsHook( void )
{
    ulDisableInterruptsCount++;
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief A deferred suspension is dispatched when the task enables preemption.
 */
void test_granular_locks_deferred_suspension_dispatched_on_enable( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTask ) );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A resume before the task enables preemption cancels the deferred
 * suspension.
 */
void test_granular_locks_deferred_suspension_resume_before_enable( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();

    vSetCurrentCore( xOtherCore );
    vTaskResume( xTask );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A resume from another core between the read of the deferred
 * suspension and its dispatch is not lost.
 *
 * Core 0 suspends the task (deferred) and then resumes it, so the task must
 * not end suspended. The resume runs when the task has read the deferred
 * suspension in xTaskPreemptionEnableWithYieldStatus() and calls
 * vTaskSuspend() to dispatch it.
 */
void test_granular_locks_deferred_suspension_resume_during_dispatch( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();

    xHookTask = xTask;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A resume from an interrupt on another core during the dispatch of a
 * deferred suspension is not lost.
 *
 * The CMock port does not model interrupt context, so the hook calls
 * xTaskResumeFromISR() from task context on the hook core.
 */
void test_granular_locks_deferred_suspension_resume_from_isr_during_dispatch( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();

    vFakePortAssertIfInterruptPriorityInvalid_Ignore();

    xHookTask = xTask;
    eHookAction = HOOK_RESUME_FROM_ISR;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );

    /* Cancelling the request does not make a task ready, so no yield is needed. */
    TEST_ASSERT_EQUAL( pdFALSE, xHookReturn );
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A deletion from another core during the dispatch of a deferred
 * suspension wins, and the dispatch does not suspend the task.
 */
void test_granular_locks_deferred_suspension_delete_during_dispatch( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();
    TCB_t * pxTCB = ( TCB_t * ) xTask;

    xHookTask = xTask;
    eHookAction = HOOK_DELETE;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/* Starts one test task at priority 1 and fills every other core with a task
 * of priority 3, so that a task of priority 2 can only preempt the test task.
 * Disables the test task's preemption, from its own core or from another core,
 * defers a suspension of it, and readies a priority 2 task. That task requests
 * the test task's core. With multiple priorities, prvYieldForTask() only pends
 * the yield of a core whose task has preemption disabled, and the task keeps
 * running. */
static TaskHandle_t prvStartWithPendingYield( BaseType_t xDisableFromOtherCore,
                                              TaskHandle_t * pxHigherTask )
{
    uint32_t i;
    TCB_t * pxTCB;

    xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1U ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;
    xHookCore = ( xTaskCore + 2 ) % configNUMBER_OF_CORES;

    if( xDisableFromOtherCore == pdFALSE )
    {
        vSetCurrentCore( xTaskCore );
        vTaskPreemptionDisable( NULL );
    }
    else
    {
        vSetCurrentCore( xOtherCore );
        vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    }

    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTaskHandles[ 0 ] );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    xTaskCreate( vSmpTestTask, "Higher", configMINIMAL_STACK_SIZE, NULL, 2, pxHigherTask );

    /* The yield of the test task's core is pending, and the task still runs. */
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xTaskCore ] );
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( *pxHigherTask ) );

    return xTaskHandles[ 0 ];
}

/**
 * @brief A yield requested while the task ran with preemption disabled is
 * performed when the task enables preemption, also when a resume cancels the
 * deferred suspension during the dispatch.
 */
void test_granular_locks_deferred_suspension_cancelled_pending_yield_own_core( void )
{
    TaskHandle_t xHigherTask = NULL;
    TaskHandle_t xTask = prvStartWithPendingYield( pdFALSE, &xHigherTask );

    xHookTask = xTask;
    eHookAction = HOOK_RESUME;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    verifySmpTask( &xHigherTask, eRunning, xTaskCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief As the test above, with the preemption count of the task changed by
 * another core: the yield requested for the task's core is performed.
 */
void test_granular_locks_deferred_suspension_cancelled_pending_yield_other_core( void )
{
    TaskHandle_t xHigherTask = NULL;
    TaskHandle_t xTask = prvStartWithPendingYield( pdTRUE, &xHigherTask );

    xHookTask = xTask;
    eHookAction = HOOK_RESUME;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xOtherCore );
    vTaskPreemptionEnable( xTask );

    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    verifySmpTask( &xHigherTask, eRunning, xTaskCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A task that blocks in a data group lock section is not left running
 * when a resume cancels its deferred suspension at the unlock.
 *
 * The test does what a blocking queue receive does inside queueLOCK() and
 * queueUNLOCK(): it takes a data group lock, places the task on an event list
 * with a block time, unlocks, and yields when the unlock did not yield. Another
 * core suspends the task inside the section, which is deferred, and a third
 * core resumes it during the dispatch of the deferred suspension at the unlock.
 */
void test_granular_locks_deferred_suspension_cancelled_while_blocking( void )
{
    static List_t xEventList;
    static portSPINLOCK_TYPE xDataGroupTaskSpinlock = portINIT_SPINLOCK_STATIC;
    TaskHandle_t xTask;
    TCB_t * pxTCB;
    BaseType_t xAlreadyYielded;
    uint32_t i;

    vListInitialise( &xEventList );

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xTask = xTaskHandles[ 0 ];
    pxTCB = ( TCB_t * ) xTask;
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;
    xHookCore = ( xTaskCore + 2 ) % configNUMBER_OF_CORES;

    /* The task locks the data group and blocks on the event list. */
    vSetCurrentCore( xTaskCore );
    taskDATA_GROUP_LOCK( &xDataGroupTaskSpinlock );
    vTaskPlaceOnEventList( &xEventList, 10 );

    /* Another core suspends the task, which is deferred inside the section. */
    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTask );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    xHookTask = xTask;
    eHookAction = HOOK_RESUME;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xTaskCore );
    xAlreadyYielded = taskDATA_GROUP_UNLOCK( &xDataGroupTaskSpinlock );

    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );

    /* queueUNLOCK() yields after a blocking call only when the unlock returns
     * pdFALSE, so the unlock must not report a yield that it did not request.
     * The CMock port can switch the task out before this point, so the state
     * checks below alone do not show it. */
    TEST_ASSERT_EQUAL( pdFALSE, xAlreadyYielded );

    /* As queueUNLOCK() does after a blocking call. */
    vFakePortYieldWithinAPI_Stub( vFakePortYieldStubCallback );

    if( xAlreadyYielded == pdFALSE )
    {
        portYIELD_WITHIN_API();
    }

    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xTask ) );
    TEST_ASSERT_EQUAL( &xEventList, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
}

/**
 * @brief Enabling preemption takes the fast path when no deferred state change
 * and no yield is pending.
 *
 * The check that no interrupt disable happens pins the implementation: the
 * fast path only masks interrupts, and the TCB critical section disables them.
 */
void test_granular_locks_preemption_enable_fast_path_without_pending_change( void )
{
    uint32_t i;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xTaskCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    vSetCurrentCore( xTaskCore );
    vTaskPreemptionDisable( NULL );

    ulDisableInterruptsCount = 0;
    vGranularLocksSetDisableInterruptsHook( prvCountDisableInterruptsHook );
    vTaskPreemptionEnable( NULL );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( 0U, ulDisableInterruptsCount );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTaskHandles[ 0 ] )->uxPreemptionDisable );
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xTaskCore );
}

/**
 * @brief Enabling preemption declines the fast path when a deferred suspension
 * is pending, and the slow path dispatches it.
 */
void test_granular_locks_preemption_enable_fast_path_declined_by_pending_change( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();

    vSetCurrentCore( xTaskCore );
    ulDisableInterruptsCount = 0;
    vGranularLocksSetDisableInterruptsHook( prvCountDisableInterruptsHook );
    vTaskPreemptionEnable( NULL );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_NOT_EQUAL( 0U, ulDisableInterruptsCount );
    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTask ) );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A deferred deletion of a task that blocked while its preemption was
 * disabled removes both list items of the task when it is dispatched.
 */
void test_granular_locks_deferred_deletion_of_blocked_task( void )
{
    static List_t xEventList;
    TaskHandle_t xTask = NULL;
    TCB_t * pxTCB;
    uint32_t i;

    vListInitialise( &xEventList );

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xTask = xTaskHandles[ 0 ];
    pxTCB = ( TCB_t * ) xTask;
    xTaskCore = pxTCB->xTaskRunState;
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;

    /* The task blocks on the event list with preemption disabled, so it keeps
     * running until it enables preemption. */
    vSetCurrentCore( xTaskCore );
    vTaskPreemptionDisable( NULL );
    vTaskPlaceOnEventList( &xEventList, 10 );
    TEST_ASSERT_EQUAL( &xEventList, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );

    /* Another core deletes the task, which is deferred. The task still runs on
     * its core, although eTaskGetState() reports it blocked. */
    vSetCurrentCore( xOtherCore );
    vTaskDelete( xTask );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &xEventList ) );
    TEST_ASSERT_EQUAL( NULL, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
}

/**
 * @brief A priority change of a task with preemption disabled is not deferred.
 * The new priority applies at once, and only the yield is pending.
 */
void test_granular_locks_priority_set_not_deferred( void )
{
    TaskHandle_t xReadyTask = NULL;
    TCB_t * pxTCB;
    uint32_t i;

    /* The test task at priority 2 and every other core at priority 3. */
    xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 2, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1U ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    /* A ready task at priority 1 that has no core. */
    xTaskCreate( vSmpTestTask, "Ready", configMINIMAL_STACK_SIZE, NULL, 1, &xReadyTask );

    vTaskStartScheduler();

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( xReadyTask ) );

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionDisable( NULL );

    /* Another core lowers the task below the ready task. */
    vSetCurrentCore( xOtherCore );
    vTaskPrioritySet( xTaskHandles[ 0 ], 0 );

    /* The priority applies at once. The core is marked to yield and the yield
     * is pending, while the task still runs on it. */
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );
    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xTaskCore ] );

    /* The pending yield is performed when the task enables preemption. */
    vSetCurrentCore( xTaskCore );
    vTaskPreemptionEnable( NULL );

    verifySmpTask( &xReadyTask, eRunning, xTaskCore );
}

/**
 * @brief A core that is marked to yield while its task has preemption disabled
 * gets the cross-core yield when another core enables the task's preemption by
 * handle, also when a resume cancels a deferred suspension during the dispatch.
 */
void test_granular_locks_deferred_suspension_cancelled_marked_core_other_core( void )
{
    TaskHandle_t xReadyTask = NULL;
    TCB_t * pxTCB;
    uint32_t i;

    /* The test task at priority 2 and every other core at priority 3. */
    xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 2, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1U ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    /* A ready task at priority 1 that has no core. */
    xTaskCreate( vSmpTestTask, "Ready", configMINIMAL_STACK_SIZE, NULL, 1, &xReadyTask );

    vTaskStartScheduler();

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;
    xHookCore = ( xTaskCore + 2 ) % configNUMBER_OF_CORES;

    /* Another core disables the task's preemption, lowers the task below the
     * ready task, which marks the task's core to yield, and suspends the task,
     * which is deferred. */
    vSetCurrentCore( xOtherCore );
    vTaskPreemptionDisable( xTaskHandles[ 0 ] );
    vTaskPrioritySet( xTaskHandles[ 0 ], 0 );
    vTaskSuspend( xTaskHandles[ 0 ] );

    TEST_ASSERT_EQUAL( TEST_TASK_SCHEDULED_TO_YIELD, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xTaskCore ] );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    xHookTask = xTaskHandles[ 0 ];
    eHookAction = HOOK_RESUME;
    vGranularLocksSetDisableInterruptsHook( prvResumeFromOtherCoreHook );

    vSetCurrentCore( xOtherCore );
    vTaskPreemptionEnable( xTaskHandles[ 0 ] );

    vGranularLocksSetDisableInterruptsHook( NULL );

    /* The ready task can only run on the task's core after a cross-core yield
     * to that core. */
    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    verifySmpTask( &xReadyTask, eRunning, xTaskCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/* The failed assertions of a test, the line of the first one and whether all
 * of them are in tasks.c. */
static uint32_t ulBlockAssertFailures = 0U;
static int lBlockFirstAssertLine = 0;
static BaseType_t xBlockAssertsInTasks = pdTRUE;

static void prvCountBlockAssertFailures( bool x,
                                         char * file,
                                         int line,
                                         int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( x == false )
    {
        if( strstr( file, "tasks.c" ) == NULL )
        {
            xBlockAssertsInTasks = pdFALSE;
        }

        if( ulBlockAssertFailures == 0U )
        {
            lBlockFirstAssertLine = line;
        }

        ulBlockAssertFailures++;
    }
}

/* Starts one task per core and disables preemption of the first task. */
static TCB_t * prvStartWithPreemptionDisabled( void )
{
    TCB_t * pxTCB;
    uint32_t i;

    ulBlockAssertFailures = 0U;
    lBlockFirstAssertLine = 0;
    xBlockAssertsInTasks = pdTRUE;
    vFakeAssert_StubWithCallback( prvCountBlockAssertFailures );

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    xOtherCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;

    vSetCurrentCore( xTaskCore );
    vTaskPreemptionDisable( NULL );

    return pxTCB;
}

/**
 * @brief A task that delays itself with preemption disabled is switched out,
 * and its preemption is still disabled.
 */
void test_granular_locks_block_delay_with_preemption_disabled( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vTaskDelay( 10 );

    TEST_ASSERT_EQUAL_INT( 0, lBlockFirstAssertLine );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_NOT_EQUAL( ( TaskHandle_t ) pxTCB, xTaskGetCurrentTaskHandleForCore( xTaskCore ) );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
}

/**
 * @brief A task with preemption disabled that leaves the ready list inside a
 * data group lock, as a blocking queue call does, is not switched out by an
 * interrupt yield before it releases the lock. Its own yield after the release
 * switches it out.
 */
void test_granular_locks_block_switched_out_only_after_data_group_unlock( void )
{
    static List_t xEventList;
    portSPINLOCK_TYPE xLock = { 0U, -1 };
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vListInitialise( &xEventList );

    taskDATA_GROUP_LOCK( &xLock );
    vTaskPlaceOnEventList( &xEventList, 10 );

    /* A yield interrupt while the task holds the data group lock. */
    vTaskSwitchContext( xTaskCore );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );

    ( void ) taskDATA_GROUP_UNLOCK( &xLock );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );

    vTaskYieldWithinAPI();

    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( &xEventList, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
}

/**
 * @brief A ready task with preemption disabled that yields within an API keeps
 * running, and the yield is pended.
 */
void test_granular_locks_block_ready_task_keeps_running( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vTaskYieldWithinAPI();

    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xTaskCore ] );
}

/**
 * @brief A deferred suspension that becomes due while the task owns the
 * scheduler suspension is carried out when the task resumes the scheduler.
 */
void test_granular_locks_deferred_suspension_due_in_own_suspension( void )
{
    TaskHandle_t xTask = prvStartWithDeferredSuspension();

    ulBlockAssertFailures = 0U;
    lBlockFirstAssertLine = 0;
    xBlockAssertsInTasks = pdTRUE;
    vFakeAssert_StubWithCallback( prvCountBlockAssertFailures );

    vSetCurrentCore( xTaskCore );
    vTaskSuspendAll();
    vTaskPreemptionEnable( NULL );

    TEST_ASSERT_EQUAL_INT( 0, lBlockFirstAssertLine );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( xTaskCore, ( ( TCB_t * ) xTask )->xTaskRunState );
    TEST_ASSERT_NOT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    ( void ) xTaskResumeAll();

    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTask ) );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, ( ( TCB_t * ) xTask )->xTaskRunState );
    TEST_ASSERT_EQUAL( 0U, ( ( TCB_t * ) xTask )->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
}

/**
 * @brief A deferred deletion that becomes due while the task owns the
 * scheduler suspension is carried out when the task resumes the scheduler.
 */
void test_granular_locks_deferred_deletion_due_in_own_suspension( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vSetCurrentCore( xOtherCore );
    vTaskDelete( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );

    vSetCurrentCore( xTaskCore );
    vTaskSuspendAll();
    vTaskPreemptionEnable( NULL );

    TEST_ASSERT_EQUAL_INT( 0, lBlockFirstAssertLine );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );

    ( void ) xTaskResumeAll();

    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    TEST_ASSERT_NOT_EQUAL( ( TaskHandle_t ) pxTCB, xTaskGetCurrentTaskHandleForCore( xTaskCore ) );
}

/**
 * @brief A suspension that another core deferred while the task ran with
 * preemption disabled is carried out when the task blocks. A notification take
 * that blocks returns the timeout result, the task is suspended with clean
 * lists, and after a resume it runs with its preemption still disabled.
 */
void test_granular_locks_deferred_suspension_served_at_block( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();
    uint32_t ulValue;

    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTaskHandles[ 0 ] );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    vSetCurrentCore( xTaskCore );
    ulValue = ulTaskNotifyTake( pdTRUE, 10 );

    TEST_ASSERT_EQUAL_INT( 0, lBlockFirstAssertLine );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulValue );
    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( NULL, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );

    vSetCurrentCore( xOtherCore );
    vTaskResume( xTaskHandles[ 0 ] );

    TEST_ASSERT_NOT_EQUAL( eSuspended, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_NOT_EQUAL( eBlocked, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
}

/**
 * @brief A deletion that another core deferred while the task ran with
 * preemption disabled is carried out when the task blocks.
 */
void test_granular_locks_deferred_deletion_served_at_block( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vSetCurrentCore( xOtherCore );
    vTaskDelete( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );

    vSetCurrentCore( xTaskCore );
    vTaskDelay( 10 );

    TEST_ASSERT_EQUAL_INT( 0, lBlockFirstAssertLine );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    TEST_ASSERT_EQUAL( NULL, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_NOT_EQUAL( ( TaskHandle_t ) pxTCB, xTaskGetCurrentTaskHandleForCore( xTaskCore ) );
}

/**
 * @brief A suspension of a task that blocked with preemption disabled acts at
 * once, because the task is not inside a data group section. After a resume
 * its preemption is still disabled.
 */
void test_granular_locks_suspension_of_blocked_task_not_deferred( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vTaskDelay( 10 );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, pxTCB->xTaskRunState );

    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTaskHandles[ 0 ] );

    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );

    vTaskResume( xTaskHandles[ 0 ] );

    TEST_ASSERT_NOT_EQUAL( eSuspended, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
}

/**
 * @brief A deletion of a task that blocked with preemption disabled acts at
 * once, and the task is freed.
 */
void test_granular_locks_deletion_of_blocked_task_not_deferred( void )
{
    UBaseType_t uxTasksBefore;
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vTaskDelay( 10 );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, pxTCB->xTaskRunState );

    uxTasksBefore = uxTaskGetNumberOfTasks();

    vSetCurrentCore( xOtherCore );
    vTaskDelete( xTaskHandles[ 0 ] );

    TEST_ASSERT_EQUAL( uxTasksBefore - 1U, uxTaskGetNumberOfTasks() );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
}

/* The task whose ready list move another core completes, and the lock whose
 * take by the task's core completes it, for the hooks below. */
static TCB_t * pxMoveTask = NULL;
static portSPINLOCK_TYPE * pxMoveLock = NULL;
static BaseType_t xMoveDone = pdFALSE;
static BaseType_t xMoveCancels = pdFALSE;

/* Completes another core's move of the task back into its ready list when the
 * task's core takes the given kernel lock, as a core that waits for that lock
 * would see it. With xMoveCancels, the other core also cancels the deferred
 * suspension, as vTaskResume() does. */
static void prvCompleteMoveHook( BaseType_t xCoreID,
                                 portSPINLOCK_TYPE * pxSpinlock )
{
    if( ( xMoveDone == pdFALSE ) && ( xCoreID == xTaskCore ) && ( pxSpinlock == pxMoveLock ) )
    {
        xMoveDone = pdTRUE;

        if( listLIST_ITEM_CONTAINER( &( pxMoveTask->xStateListItem ) ) != NULL )
        {
            ( void ) uxListRemove( &( pxMoveTask->xStateListItem ) );
        }

        if( listLIST_ITEM_CONTAINER( &( pxMoveTask->xEventListItem ) ) != NULL )
        {
            ( void ) uxListRemove( &( pxMoveTask->xEventListItem ) );
        }

        vListInsertEnd( &( pxReadyTasksLists[ pxMoveTask->uxPriority ] ), &( pxMoveTask->xStateListItem ) );

        if( xMoveCancels != pdFALSE )
        {
            pxMoveTask->uxDeferredStateChange &= ~TEST_DEFERRED_SUSPENSION;
        }
    }
}

/**
 * @brief The block test of a task's own yield waits for the kernel ISR lock.
 *
 * Another core moves the running task between ready lists, as
 * vTaskPrioritySet() does, and the task's state list item has no list for a
 * moment. The task has preemption disabled and a deferred suspension. Its
 * yield must not take it as blocked, so the suspension stays deferred and the
 * task keeps running.
 */
void test_granular_locks_block_test_waits_for_ready_list_move( void )
{
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTaskHandles[ 0 ] );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );

    /* The other core is in the middle of the move. */
    ( void ) uxListRemove( &( pxTCB->xStateListItem ) );

    pxMoveTask = pxTCB;
    pxMoveLock = &xISRSpinlock;
    xMoveDone = pdFALSE;
    xMoveCancels = pdFALSE;
    vGranularLocksSetGetSpinlockHook( prvCompleteMoveHook );

    vSetCurrentCore( xTaskCore );
    vTaskYieldWithinAPI();

    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xMoveDone );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );
    TEST_ASSERT_NOT_EQUAL( 0U, pxTCB->uxDeferredStateChange & TEST_DEFERRED_SUSPENSION );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );
}

/**
 * @brief A task that is woken while it serves its deferred suspension at a
 * block, and whose suspension is cancelled, runs on and drops the block mark.
 * A tick while it later holds a data group lock with its state list item off
 * the ready list does not switch it out.
 */
void test_granular_locks_block_mark_cleared_when_woken_during_serve( void )
{
    static List_t xEventList;
    portSPINLOCK_TYPE xLock = { 0U, -1 };
    TCB_t * pxTCB = prvStartWithPreemptionDisabled();

    vListInitialise( &xEventList );

    vSetCurrentCore( xOtherCore );
    vTaskSuspend( xTaskHandles[ 0 ] );

    /* The task blocks. Another core wakes it and cancels the suspension while
     * the task serves the request, which takes the kernel task lock. */
    vSetCurrentCore( xTaskCore );
    vTaskPlaceOnEventList( &xEventList, 10 );

    pxMoveTask = pxTCB;
    pxMoveLock = &xTaskSpinlock;
    xMoveDone = pdFALSE;
    xMoveCancels = pdTRUE;
    vGranularLocksSetGetSpinlockHook( prvCompleteMoveHook );

    vTaskYieldWithinAPI();

    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xMoveDone );
    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );

    /* A data group lock section that leaves the ready list, then a tick. */
    taskDATA_GROUP_LOCK( &xLock );
    vTaskPlaceOnEventList( &xEventList, 10 );
    vTaskSwitchContext( xTaskCore );

    TEST_ASSERT_EQUAL( xTaskCore, pxTCB->xTaskRunState );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulBlockAssertFailures );
}
