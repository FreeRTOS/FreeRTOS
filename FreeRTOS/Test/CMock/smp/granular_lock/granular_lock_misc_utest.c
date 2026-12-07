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
/*! @file granular_lock_misc_utest.c */

/*
 * Granular lock paths of the tick, the queue unlock, the scheduler resume, the
 * event group set and the yield inside a data group critical section.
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
#include "queue.h"
#include "event_groups.h"
#include "semphr.h"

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

/* The value of queueLOCKED_UNMODIFIED and queueUNLOCKED in queue.c. */
#define TEST_QUEUE_LOCKED_UNMODIFIED    ( ( int8_t ) 0 )
#define TEST_QUEUE_UNLOCKED             ( ( int8_t ) -1 )

/* ===========================  EXTERN FUNCTIONS  =========================== */

extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern volatile TCB_t * pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern List_t xTasksWaitingTermination;
extern List_t xPendingReadyList;
extern List_t xSuspendedTaskList;
extern List_t pxReadyTasksLists[ configMAX_PRIORITIES ];

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The interrupt mask level of each simulated core, for the FromISR mask fakes
 * of this file. */
static UBaseType_t uxMaskLevel[ configNUMBER_OF_CORES ] = { 0U };

/* The queue and the core that the interrupt hook receives from. */
static QueueHandle_t xHookQueue = NULL;
static TaskHandle_t xHookWaiter = NULL;
static BaseType_t xHookCore = -1;
static BaseType_t xHookCalled = pdFALSE;

static UBaseType_t prvSetInterruptMaskFromISR( int cmock_num_calls );
static void prvClearInterruptMaskFromISR( UBaseType_t uxNewMaskValue,
                                          int cmock_num_calls );

/* ============================  Unity Fixtures  ============================ */

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    vFakePortYieldWithinAPI_Stub( vFakePortYieldStubCallback );
    vFakePortAssertIfInterruptPriorityInvalid_Ignore();
    memset( uxMaskLevel, 0, sizeof( uxMaskLevel ) );
    ulFakePortSetInterruptMaskFromISR_Stub( prvSetInterruptMaskFromISR );
    vFakePortClearInterruptMaskFromISR_Stub( prvClearInterruptMaskFromISR );
    xHookQueue = NULL;
    xHookWaiter = NULL;
    xHookCore = -1;
    xHookCalled = pdFALSE;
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

/* The FromISR mask fakes of granular_lock_utest_common.c expect every set to
 * be cleared in reverse order. The kernel clears the mask only when the outer
 * FromISR critical section exits, with the state that the outer set saved, as
 * on hardware. These fakes model that. */
static UBaseType_t prvSetInterruptMaskFromISR( int cmock_num_calls )
{
    const BaseType_t xCoreID = ( BaseType_t ) portGET_CORE_ID();
    const UBaseType_t uxPrevious = uxMaskLevel[ xCoreID ];

    ( void ) cmock_num_calls;
    uxMaskLevel[ xCoreID ] = 1U;

    return uxPrevious;
}

static void prvClearInterruptMaskFromISR( UBaseType_t uxNewMaskValue,
                                          int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    uxMaskLevel[ portGET_CORE_ID() ] = uxNewMaskValue;
}

/* Creates a task of priority uxFirstPriority as xTaskHandles[ 0 ], fills every
 * other core but one with tasks of priority uxOtherPriority, starts the
 * scheduler and returns the core of xTaskHandles[ 0 ]. */
static BaseType_t prvStart( UBaseType_t uxFirstPriority,
                            UBaseType_t uxOtherPriority,
                            uint32_t ulOtherTasks )
{
    uint32_t i;
    BaseType_t xCore;

    xTaskCreate( vSmpTestTask, "First", configMINIMAL_STACK_SIZE, NULL, uxFirstPriority, &xTaskHandles[ 0 ] );

    for( i = 1; i <= ulOtherTasks; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, uxOtherPriority, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCore >= 0 ) && ( xCore < configNUMBER_OF_CORES ) );

    return xCore;
}

/* At the first interrupt disable while xHookQueue is locked, receives an item
 * from it in an interrupt on xHookCore. */
static void prvReceiveFromISRWhileLockedHook( void )
{
    Queue_t * pxQueue = ( Queue_t * ) xHookQueue;

    if( ( xHookCalled == pdFALSE ) && ( pxQueue->cRxLock == TEST_QUEUE_LOCKED_UNMODIFIED ) )
    {
        BaseType_t xCallingCore = ( BaseType_t ) portGET_CORE_ID();
        BaseType_t xWoken = pdFALSE;
        uint32_t ulValue = 0U;

        xHookCalled = pdTRUE;
        vSetCurrentCore( xHookCore );
        TEST_ASSERT_EQUAL( pdPASS, xQueueReceiveFromISR( xHookQueue, &ulValue, &xWoken ) );

        /* While the queue is locked the interrupt only counts the removal, and
         * the waiting sender stays on the event list until the unlock. */
        TEST_ASSERT_EQUAL( TEST_QUEUE_LOCKED_UNMODIFIED + 1, pxQueue->cRxLock );
        TEST_ASSERT_EQUAL( &( pxQueue->xTasksWaitingToSend ), listLIST_ITEM_CONTAINER( &( ( ( TCB_t * ) xHookWaiter )->xEventListItem ) ) );
        TEST_ASSERT_EQUAL( pdFALSE, xWoken );

        vSetCurrentCore( xCallingCore );
    }
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief The tick does not yield a core whose task has preemption disabled.
 * The task woken by the tick runs on that core when the task enables
 * preemption.
 *
 * Every other core runs a task of priority 3, so the delayed task of priority
 * 2 can only take the core of the task of priority 1.
 */
void test_granular_locks_tick_skips_core_with_preemption_disabled( void )
{
    TaskHandle_t xDelayed = NULL;
    BaseType_t xCore = prvStart( 1, 3, configNUMBER_OF_CORES - 2U );
    BaseType_t xOtherCore = ( xCore + 1 ) % configNUMBER_OF_CORES;
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    /* The task of priority 2 preempts the task of priority 1, then delays, and
     * the task of priority 1 runs again. */
    vSetCurrentCore( xOtherCore );
    xTaskCreate( vSmpTestTask, "Delayed", configMINIMAL_STACK_SIZE, NULL, 2, &xDelayed );
    verifySmpTask( &xDelayed, eRunning, xCore );
    vSetCurrentCore( xCore );
    vTaskDelay( 1 );
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xCore );
    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xDelayed ) );

    vTaskPreemptionDisable( NULL );

    /* The tick wakes the delayed task. Its core is the only one it can
     * preempt, and that core has preemption disabled. */
    vSetCurrentCore( xOtherCore );
    ( void ) xTaskIncrementTick();

    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xCore );
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( xDelayed ) );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xCore ] );
    TEST_ASSERT_EQUAL( 1U, pxTCB->uxPreemptionDisable );

    vSetCurrentCore( xCore );
    vTaskPreemptionEnable( NULL );

    verifySmpTask( &xDelayed, eRunning, xCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
}

/**
 * @brief An item that an interrupt removes while a task holds the queue locked
 * wakes the task that waits to send when the queue is unlocked.
 */
void test_granular_locks_queue_unlock_wakes_sender_after_isr_receive( void )
{
    QueueHandle_t xQueue = xQueueCreate( 1, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xSenderCore;
    BaseType_t xCallerCore;
    uint32_t ulValue = 1U;

    TEST_ASSERT_NOT_NULL( xQueue );
    xSenderCore = prvStart( 2, 1, configNUMBER_OF_CORES - 1U );
    xCallerCore = ( xSenderCore + 1 ) % configNUMBER_OF_CORES;

    /* The queue is full, and the sender waits to send. */
    vSetCurrentCore( xCallerCore );
    TEST_ASSERT_EQUAL( pdPASS, xQueueSend( xQueue, &ulValue, 0 ) );
    vSetCurrentCore( xSenderCore );
    vTaskPlaceOnEventList( &( pxQueue->xTasksWaitingToSend ), portMAX_DELAY );
    portYIELD_WITHIN_API();
    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xTaskHandles[ 0 ] ) );

    xHookQueue = xQueue;
    xHookWaiter = xTaskHandles[ 0 ];
    xHookCore = ( xSenderCore + 2 ) % configNUMBER_OF_CORES;

    /* The queue is not empty, so the caller does not wait, but it locks and
     * unlocks the queue. */
    vSetCurrentCore( xCallerCore );
    vGranularLocksSetDisableInterruptsHook( prvReceiveFromISRWhileLockedHook );
    vQueueWaitForMessageRestrictedFromTime( xQueue, xTaskGetTickCount(), 10, pdFALSE );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cRxLock );
    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxQueue->xTasksWaitingToSend ) ) );
    TEST_ASSERT_EQUAL( 0U, uxQueueMessagesWaiting( xQueue ) );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xTaskHandles[ 0 ] ) );
}

/**
 * @brief A task that an interrupt resumes while the scheduler is suspended
 * gets a core when the scheduler is resumed.
 */
void test_granular_locks_resume_all_yields_for_pending_ready_task( void )
{
    TaskHandle_t xSuspended = NULL;
    BaseType_t xCore;

    /* A task of priority 2 that is suspended before the scheduler starts. */
    xTaskCreate( vSmpTestTask, "Suspended", configMINIMAL_STACK_SIZE, NULL, 2, &xSuspended );
    vTaskSuspend( xSuspended );

    xCore = prvStart( 1, 1, configNUMBER_OF_CORES - 1U );
    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xSuspended ) );

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    ( void ) xTaskResumeFromISR( xSuspended );

    /* While the scheduler is suspended the task waits with its event list
     * item in the pending ready list, and its state list item stays in the
     * suspended list until xTaskResumeAll() moves it. */
    TEST_ASSERT_EQUAL( &xPendingReadyList, listLIST_ITEM_CONTAINER( &( ( ( TCB_t * ) xSuspended )->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( &xSuspendedTaskList, listLIST_ITEM_CONTAINER( &( ( ( TCB_t * ) xSuspended )->xStateListItem ) ) );

    ( void ) xTaskResumeAll();

    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xSuspended ) );
}

/**
 * @brief Setting a bit of an event group wakes the task that waits for it.
 */
void test_granular_locks_event_group_set_bits_wakes_waiter( void )
{
    EventGroupHandle_t xEventGroup = xEventGroupCreate();
    EventGroup_t * pxEventGroup = ( EventGroup_t * ) xEventGroup;
    BaseType_t xWaiterCore;
    TCB_t * pxWaiter;

    TEST_ASSERT_NOT_NULL( xEventGroup );
    xWaiterCore = prvStart( 2, 1, configNUMBER_OF_CORES - 1U );
    pxWaiter = ( TCB_t * ) xTaskHandles[ 0 ];

    /* The task of priority 2 waits for bit 0, as xEventGroupWaitBits() places
     * it. */
    vSetCurrentCore( xWaiterCore );
    vTaskPlaceOnUnorderedEventList( &( pxEventGroup->xTasksWaitingForBits ), ( EventBits_t ) 0x01U, portMAX_DELAY );
    portYIELD_WITHIN_API();
    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xTaskHandles[ 0 ] ) );

    vSetCurrentCore( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES );
    ( void ) xEventGroupSetBits( xEventGroup, ( EventBits_t ) 0x01U );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxEventGroup->xTasksWaitingForBits ) ) );
    TEST_ASSERT_EQUAL( NULL, listLIST_ITEM_CONTAINER( &( pxWaiter->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xTaskHandles[ 0 ] ) );
}

/**
 * @brief A yield requested inside a data group critical section only pends
 * the yield, and the task keeps running until it exits the section.
 */
void test_granular_locks_yield_within_api_in_data_group_critical_section( void )
{
    static portSPINLOCK_TYPE xDataGroupTaskSpinlock = portINIT_SPINLOCK_STATIC;
    static portSPINLOCK_TYPE xDataGroupISRSpinlock = portINIT_SPINLOCK_STATIC;
    BaseType_t xCore = prvStart( 1, 1, configNUMBER_OF_CORES - 1U );

    xDataGroupTaskSpinlock.uxLockCount = 0;
    xDataGroupISRSpinlock.uxLockCount = 0;

    vSetCurrentCore( xCore );
    taskDATA_GROUP_ENTER_CRITICAL( &xDataGroupTaskSpinlock, &xDataGroupISRSpinlock );
    vTaskYieldWithinAPI();

    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xCore );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPendings[ xCore ] );

    taskDATA_GROUP_EXIT_CRITICAL( &xDataGroupTaskSpinlock, &xDataGroupISRSpinlock );

    /* The pending yield is performed when the section exits. */
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ xCore ] );
}

/**
 * @brief A suspension of a task that waits for termination leaves the task in
 * the termination list, because a deletion is final.
 *
 * One core deletes a task that runs on another core, so the task waits in the
 * termination list until the idle task frees it. A third core then suspends
 * the task.
 */
void test_granular_locks_suspend_of_task_waiting_for_termination( void )
{
    BaseType_t xCore = prvStart( 1, 1, configNUMBER_OF_CORES - 1U );
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    vSetCurrentCore( ( xCore + 1 ) % configNUMBER_OF_CORES );
    vTaskDelete( xTaskHandles[ 0 ] );
    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );

    vSetCurrentCore( ( xCore + 2 ) % configNUMBER_OF_CORES );
    vTaskSuspend( xTaskHandles[ 0 ] );

    TEST_ASSERT_EQUAL( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );
}

/**
 * @brief A mutex holder gives back an inherited priority. It returns to its
 * base priority and to the ready list of that priority, its count of held
 * mutexes drops, and a yield is reported.
 *
 * The priority is inherited as xQueueSemaphoreTake() does it, by
 * xTaskPriorityInherit() from the core of the task of higher priority.
 */
void test_granular_locks_priority_disinherit_of_inherited_priority( void )
{
    SemaphoreHandle_t xMutex = xSemaphoreCreateMutex();
    BaseType_t xHigherCore;
    BaseType_t xHolderCore;
    TCB_t * pxHolder;

    TEST_ASSERT_NOT_NULL( xMutex );

    /* The task of priority 2 and a task of priority 1 for every other core. */
    xHigherCore = prvStart( 2, 1, configNUMBER_OF_CORES - 1U );
    pxHolder = ( TCB_t * ) xTaskHandles[ 1 ];
    xHolderCore = pxHolder->xTaskRunState;
    TEST_ASSERT_TRUE( ( xHolderCore >= 0 ) && ( xHolderCore < configNUMBER_OF_CORES ) );

    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutex, 0 ) );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxMutexesHeld );

    vSetCurrentCore( xHigherCore );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( 2U, pxHolder->uxPriority );

    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityDisinherit( xTaskHandles[ 1 ] ) );

    TEST_ASSERT_EQUAL( 1U, pxHolder->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxBasePriority );
    TEST_ASSERT_EQUAL( 0U, pxHolder->uxMutexesHeld );
    TEST_ASSERT_EQUAL( &( pxReadyTasksLists[ 1 ] ), listLIST_ITEM_CONTAINER( &( pxHolder->xStateListItem ) ) );
}
