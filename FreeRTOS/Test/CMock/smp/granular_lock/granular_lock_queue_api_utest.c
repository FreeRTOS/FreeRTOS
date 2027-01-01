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
/*! @file granular_lock_queue_api_utest.c */

/*
 * Queue API paths that run only with granular locks: a send or a FromISR call
 * that wakes a task waiting on the queue, and the unlock of a locked queue
 * after an interrupt added an item.
 *
 * A task that waits on a queue is set up by placing it on the queue's event
 * list and yielding, which is the state that a blocking call leaves. A
 * blocking call itself cannot run in CMock, because it loops when the task is
 * not woken.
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

extern TCB_t * volatile pxCurrentTCBs[ configNUMBER_OF_CORES ];

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The queue and the core that the interrupt hook sends from. */
static QueueHandle_t xHookQueue = NULL;
static BaseType_t xHookCore = -1;
static BaseType_t xHookCalled = pdFALSE;
static BaseType_t xHookWoken = pdFALSE;

/* The interrupt mask level of each simulated core, for the FromISR mask fakes
 * of this file. */
static UBaseType_t uxMaskLevel[ configNUMBER_OF_CORES ] = { 0U };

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
    xHookCore = -1;
    xHookCalled = pdFALSE;
    xHookWoken = pdFALSE;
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
 * on hardware. These fakes model that: a set returns the previous mask level,
 * and a clear restores the level it is given. */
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


/* Creates a waiting task of priority uxWaiterPriority as xTaskHandles[ 0 ] and
 * a task of priority 1 for every other core, starts the scheduler, and returns
 * the core that the waiting task ran on. */
static BaseType_t prvStart( UBaseType_t uxWaiterPriority )
{
    uint32_t i;
    BaseType_t xCore;

    xTaskCreate( vSmpTestTask, "Waiter", configMINIMAL_STACK_SIZE, NULL, uxWaiterPriority, &xTaskHandles[ 0 ] );

    for( i = 1; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCore >= 0 ) && ( xCore < configNUMBER_OF_CORES ) );

    return xCore;
}

/* The running task of xCore waits on pxEventList, as a blocking call does. */
static void prvWaitOnList( BaseType_t xCore,
                           List_t * pxEventList )
{
    vSetCurrentCore( xCore );
    vTaskPlaceOnEventList( pxEventList, portMAX_DELAY );
    portYIELD_WITHIN_API();
}

/* At the first interrupt disable while xHookQueue is locked and the running
 * task of the core waits on it, sends an item to it from an interrupt on
 * xHookCore. */
static void prvSendFromISRWhileLockedHook( void )
{
    Queue_t * pxQueue = ( Queue_t * ) xHookQueue;

    if( ( xHookCalled == pdFALSE ) && ( pxQueue->cTxLock == TEST_QUEUE_LOCKED_UNMODIFIED ) &&
        ( listLIST_ITEM_CONTAINER( &( pxCurrentTCBs[ portGET_CORE_ID() ]->xEventListItem ) ) == &( pxQueue->xTasksWaitingToReceive ) ) )
    {
        BaseType_t xCallingCore = ( BaseType_t ) portGET_CORE_ID();
        uint32_t ulValue = 1U;

        xHookCalled = pdTRUE;
        vSetCurrentCore( xHookCore );
        TEST_ASSERT_EQUAL( pdPASS, xQueueSendFromISR( xHookQueue, &ulValue, &xHookWoken ) );

        /* While the queue is locked the interrupt only counts the item, and
         * the waiting task stays on the event list until the unlock. */
        TEST_ASSERT_EQUAL( TEST_QUEUE_LOCKED_UNMODIFIED + 1, pxQueue->cTxLock );
        TEST_ASSERT_EQUAL( &( pxQueue->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( ( ( TCB_t * ) xTaskHandles[ 0 ] )->xEventListItem ) ) );

        vSetCurrentCore( xCallingCore );
    }
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief A send to a queue removes the task that waits to receive from it.
 */
void test_granular_locks_queue_send_wakes_waiting_receiver( void )
{
    QueueHandle_t xQueue = xQueueCreate( 1, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    TCB_t * pxWaiter;
    BaseType_t xWaiterCore;
    uint32_t ulValue = 1U;

    TEST_ASSERT_NOT_NULL( xQueue );
    xWaiterCore = prvStart( 1 );
    pxWaiter = ( TCB_t * ) xTaskHandles[ 0 ];

    prvWaitOnList( xWaiterCore, &( pxQueue->xTasksWaitingToReceive ) );
    TEST_ASSERT_EQUAL( eBlocked, eTaskGetState( xTaskHandles[ 0 ] ) );

    vSetCurrentCore( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES );
    TEST_ASSERT_EQUAL( pdPASS, xQueueSend( xQueue, &ulValue, 0 ) );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxQueue->xTasksWaitingToReceive ) ) );
    TEST_ASSERT_EQUAL( NULL, listLIST_ITEM_CONTAINER( &( pxWaiter->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( eReady, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_EQUAL( 1U, uxQueueMessagesWaiting( xQueue ) );
}

/**
 * @brief A send from an interrupt removes the task that waits to receive.
 *
 * The woken task has a higher priority than every task of priority 1, and it
 * is given another core than the interrupted one, so the interrupted core
 * does not have to yield and the woken flag stays pdFALSE.
 */
void test_granular_locks_queue_send_from_isr_wakes_waiting_receiver( void )
{
    QueueHandle_t xQueue = xQueueCreate( 1, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xWaiterCore;
    BaseType_t xWoken = pdFALSE;
    uint32_t ulValue = 1U;

    TEST_ASSERT_NOT_NULL( xQueue );
    xWaiterCore = prvStart( 2 );

    prvWaitOnList( xWaiterCore, &( pxQueue->xTasksWaitingToReceive ) );

    vSetCurrentCore( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES );
    TEST_ASSERT_EQUAL( pdPASS, xQueueSendFromISR( xQueue, &ulValue, &xWoken ) );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxQueue->xTasksWaitingToReceive ) ) );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_NOT_EQUAL( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES, ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState );
    TEST_ASSERT_EQUAL( pdFALSE, xWoken );
    TEST_ASSERT_EQUAL( 0U, uxMaskLevel[ ( xWaiterCore + 1 ) % configNUMBER_OF_CORES ] );
    TEST_ASSERT_EQUAL( 1U, uxQueueMessagesWaiting( xQueue ) );
}

/**
 * @brief A send from an interrupt reports a higher priority task woken when
 * the woken task must preempt the task of the interrupted core.
 *
 * Every other core runs a task of priority 3, so the waiting task of priority 2
 * can only preempt the task of priority 1 on the interrupted core.
 */
void test_granular_locks_queue_send_from_isr_woken_on_interrupted_core( void )
{
    QueueHandle_t xQueue = xQueueCreate( 1, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    TaskHandle_t xWaiter = NULL;
    BaseType_t xCore;
    BaseType_t xWoken = pdFALSE;
    uint32_t ulValue = 1U;
    uint32_t i;

    TEST_ASSERT_NOT_NULL( xQueue );

    /* A task of priority 1 and a task of priority 3 for every other core. */
    xTaskCreate( vSmpTestTask, "Low", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );

    for( i = 1; i < ( configNUMBER_OF_CORES - 1U ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    xCore = ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCore >= 0 ) && ( xCore < configNUMBER_OF_CORES ) );

    /* The waiting task of priority 2 preempts the task of priority 1, then
     * waits on the queue, and the task of priority 1 runs again. */
    vSetCurrentCore( 0 );
    xTaskCreate( vSmpTestTask, "Waiter", configMINIMAL_STACK_SIZE, NULL, 2, &xWaiter );
    verifySmpTask( &xWaiter, eRunning, xCore );
    prvWaitOnList( xCore, &( pxQueue->xTasksWaitingToReceive ) );
    verifySmpTask( &xTaskHandles[ 0 ], eRunning, xCore );

    vSetCurrentCore( xCore );
    TEST_ASSERT_EQUAL( pdPASS, xQueueSendFromISR( xQueue, &ulValue, &xWoken ) );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxQueue->xTasksWaitingToReceive ) ) );
    TEST_ASSERT_EQUAL( pdTRUE, xWoken );

    /* The interrupt exit yields, as portYIELD_FROM_ISR( xWoken ) does, and the
     * woken task runs on the interrupted core. */
    vFakePortYieldStubCallback( 0 );

    verifySmpTask( &xWaiter, eRunning, xCore );
    verifySmpTask( &xTaskHandles[ 0 ], eReady, taskTASK_NOT_RUNNING );
}

/**
 * @brief A give from an interrupt removes the task that waits to take a
 * semaphore.
 */
void test_granular_locks_semaphore_give_from_isr_wakes_waiting_taker( void )
{
    SemaphoreHandle_t xSemaphore = xSemaphoreCreateBinary();
    Queue_t * pxQueue = ( Queue_t * ) xSemaphore;
    BaseType_t xWaiterCore;
    BaseType_t xWoken = pdFALSE;

    TEST_ASSERT_NOT_NULL( xSemaphore );
    xWaiterCore = prvStart( 2 );

    prvWaitOnList( xWaiterCore, &( pxQueue->xTasksWaitingToReceive ) );

    vSetCurrentCore( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGiveFromISR( xSemaphore, &xWoken ) );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxQueue->xTasksWaitingToReceive ) ) );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_NOT_EQUAL( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES, ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState );
    TEST_ASSERT_EQUAL( pdFALSE, xWoken );
    TEST_ASSERT_EQUAL( 0U, uxMaskLevel[ ( xWaiterCore + 1 ) % configNUMBER_OF_CORES ] );
    TEST_ASSERT_EQUAL( 1U, uxSemaphoreGetCount( xSemaphore ) );
}

/**
 * @brief A receive from an interrupt removes the task that waits to send to a
 * full queue.
 */
void test_granular_locks_queue_receive_from_isr_wakes_waiting_sender( void )
{
    QueueHandle_t xQueue = xQueueCreate( 1, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xWaiterCore;
    BaseType_t xWoken = pdFALSE;
    uint32_t ulValue = 1U;

    TEST_ASSERT_NOT_NULL( xQueue );
    xWaiterCore = prvStart( 2 );

    vSetCurrentCore( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES );
    TEST_ASSERT_EQUAL( pdPASS, xQueueSend( xQueue, &ulValue, 0 ) );

    prvWaitOnList( xWaiterCore, &( pxQueue->xTasksWaitingToSend ) );

    vSetCurrentCore( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES );
    TEST_ASSERT_EQUAL( pdPASS, xQueueReceiveFromISR( xQueue, &ulValue, &xWoken ) );

    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &( pxQueue->xTasksWaitingToSend ) ) );
    TEST_ASSERT_EQUAL( eRunning, eTaskGetState( xTaskHandles[ 0 ] ) );
    TEST_ASSERT_NOT_EQUAL( ( xWaiterCore + 1 ) % configNUMBER_OF_CORES, ( ( TCB_t * ) xTaskHandles[ 0 ] )->xTaskRunState );
    TEST_ASSERT_EQUAL( pdFALSE, xWoken );
    TEST_ASSERT_EQUAL( 0U, uxMaskLevel[ ( xWaiterCore + 1 ) % configNUMBER_OF_CORES ] );
    TEST_ASSERT_EQUAL( 0U, uxQueueMessagesWaiting( xQueue ) );
}

/**
 * @brief An item that an interrupt adds while a task holds the queue locked
 * wakes the highest priority waiting task when the queue is unlocked.
 *
 * vQueueWaitForMessageRestrictedFromTime(), the timer task wait of granular
 * locks, locks the queue, places the calling task on the event list and
 * unlocks the queue, all in one call. The hook sends from
 * an interrupt on another core while the queue is locked, which only counts
 * the item in cTxLock. The unlock then wakes the waiting task of priority 2
 * that was already on the list, and the calling task stays on it.
 */
void test_granular_locks_queue_unlock_wakes_receiver_after_isr_send( void )
{
    QueueHandle_t xQueue = xQueueCreate( 1, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xWaiterCore;
    BaseType_t xCallerCore;
    TCB_t * pxWaiter;
    TCB_t * pxCaller;

    TEST_ASSERT_NOT_NULL( xQueue );
    xWaiterCore = prvStart( 2 );
    pxWaiter = ( TCB_t * ) xTaskHandles[ 0 ];

    prvWaitOnList( xWaiterCore, &( pxQueue->xTasksWaitingToReceive ) );

    xCallerCore = ( xWaiterCore + 1 ) % configNUMBER_OF_CORES;
    xHookCore = ( xWaiterCore + 2 ) % configNUMBER_OF_CORES;
    xHookQueue = xQueue;
    vSetCurrentCore( xCallerCore );
    pxCaller = ( TCB_t * ) pxCurrentTCBs[ xCallerCore ];

    vGranularLocksSetDisableInterruptsHook( prvSendFromISRWhileLockedHook );
    vQueueWaitForMessageRestrictedFromTime( xQueue, xTaskGetTickCount(), 10, pdFALSE );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );

    /* The interrupt only counted the item while the queue was locked. */
    TEST_ASSERT_EQUAL( pdFALSE, xHookWoken );

    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cTxLock );
    TEST_ASSERT_EQUAL( NULL, listLIST_ITEM_CONTAINER( &( pxWaiter->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( &( pxQueue->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxCaller->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 1U, uxQueueMessagesWaiting( xQueue ) );
}
