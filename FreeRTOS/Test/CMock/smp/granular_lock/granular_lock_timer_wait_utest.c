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


/* The timer task wait of granular locks. The timer task reads the time without
 * a suspension and waits with vQueueWaitForMessageRestrictedFromTime(), which
 * takes the timer queue lock before it suspends the scheduler, and places the
 * task with xTaskPlaceOnEventListRestrictedFromTime() for the ticks that are
 * left since the time was read. configASSERT() is defined in this suite, so the
 * lock order check is on. */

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

/* The value of queueUNLOCKED in queue.c. */
#define TEST_QUEUE_UNLOCKED    ( ( int8_t ) -1 )

/* The wait of the cases, in ticks. */
#define TEST_WAIT_TICKS        ( ( TickType_t ) 10 )

/* ===========================  EXTERN FUNCTIONS  =========================== */

extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile TCB_t * pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern volatile TickType_t xTickCount;
extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern volatile UBaseType_t uxSchedulerSuspended;
extern List_t xSuspendedTaskList;

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The failed assertions since the last reset, in any file. */
static uint32_t ulAssertFailures = 0U;

/* The explicit yields, portYIELD() and portYIELD_WITHIN_API(). */
static uint32_t ulYields = 0U;

/* The yields on the core of pxWaitingTCB after it was switched out. */
static TCB_t * pxWaitingTCB = NULL;
static BaseType_t xWaitingCore = -1;
static uint32_t ulYieldsAfterSwitchOut = 0U;

/* The queue that the interrupt hook pends a yield in. */
static QueueHandle_t xHookQueue = NULL;
static BaseType_t xHookCalled = pdFALSE;

/* ============================  Unity Fixtures  ============================ */

static void prvCountAssertFailures( bool x,
                                    char * file,
                                    int line,
                                    int cmock_num_calls )
{
    ( void ) file;
    ( void ) line;
    ( void ) cmock_num_calls;

    if( x == false )
    {
        ulAssertFailures++;
    }
}

static void prvCountYield( int cmock_num_calls )
{
    ulYields++;

    if( ( pxWaitingTCB != NULL ) && ( portGET_CORE_ID() == xWaitingCore ) &&
        ( pxCurrentTCBs[ xWaitingCore ] != pxWaitingTCB ) )
    {
        ulYieldsAfterSwitchOut++;
    }

    vFakePortYieldStubCallback( cmock_num_calls );
}

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    vFakeAssert_StubWithCallback( prvCountAssertFailures );
    vFakePortAssertIfInterruptPriorityInvalid_Ignore();
    vFakePortYield_StubWithCallback( prvCountYield );
    vFakePortYieldWithinAPI_Stub( prvCountYield );
    ulAssertFailures = 0U;
    ulYields = 0U;
    xHookQueue = NULL;
    xHookCalled = pdFALSE;
    pxWaitingTCB = NULL;
    xWaitingCore = -1;
    ulYieldsAfterSwitchOut = 0U;
}

/*! called after each testcase */
void tearDown( void )
{
    vGranularLocksSetDisableInterruptsHook( NULL );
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

/* Starts the scheduler with one task on every core, makes the core of the
 * first task the current core and returns it. */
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
    vSetCurrentCore( xCore );
    ulAssertFailures = 0U;
    ulYields = 0U;

    return xCore;
}

/* Places the running task of the current core with the scheduler suspended,
 * as vQueueWaitForMessageRestrictedFromTime() does, and checks the result. A
 * placed task waits on pxEventList, and until xTickCount + xTicksLeft on the
 * delayed list or, with xWaitIndefinitely, on the suspended list. */
static void prvPlaceAndCheck( TickType_t xTicksSinceTimeNow,
                              TickType_t xTicksToWait,
                              BaseType_t xWaitIndefinitely,
                              BaseType_t xExpectPlaced,
                              TickType_t xTicksLeft )
{
    List_t xEventList;
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    List_t * pxStateList = listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) );
    const TickType_t xTimeNow = ( TickType_t ) ( xTickCount - xTicksSinceTimeNow );
    BaseType_t xPlaced;

    vListInitialise( &xEventList );

    vTaskSuspendAll();
    xPlaced = xTaskPlaceOnEventListRestrictedFromTime( &xEventList, xTimeNow, xTicksToWait, xWaitIndefinitely );

    TEST_ASSERT_EQUAL( xExpectPlaced, xPlaced );

    if( xExpectPlaced != pdFALSE )
    {
        TEST_ASSERT_EQUAL_PTR( &xEventList, listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );

        if( xWaitIndefinitely != pdFALSE )
        {
            TEST_ASSERT_EQUAL_PTR( &xSuspendedTaskList, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
        }
        else
        {
            TEST_ASSERT_EQUAL_UINT32( xTickCount + xTicksLeft, listGET_LIST_ITEM_VALUE( &( pxTCB->xStateListItem ) ) );
        }
    }
    else
    {
        TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
        TEST_ASSERT_EQUAL_PTR( pxStateList, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    }

    /* The caller suspends the scheduler, so the function itself does not. */
    TEST_ASSERT_EQUAL( 1U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
    ( void ) xTaskResumeAll();
}

/* At the first interrupt disable with xHookQueue locked and the scheduler
 * suspended, pends a yield for the current core, as a task readied in the
 * suspension does. */
static void prvPendYieldWhileLockedHook( void )
{
    Queue_t * pxQueue = ( Queue_t * ) xHookQueue;

    if( ( xHookCalled == pdFALSE ) && ( uxSchedulerSuspended != 0U ) &&
        ( pxQueue->cRxLock != TEST_QUEUE_UNLOCKED ) )
    {
        xHookCalled = pdTRUE;
        xYieldPendings[ portGET_CORE_ID() ] = pdTRUE;
    }
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief With no tick since the time was read the task is placed for the
 * whole wait.
 */
void test_granular_locks_timer_wait_place_no_tick_elapsed( void )
{
    ( void ) prvStart();
    prvPlaceAndCheck( 0, TEST_WAIT_TICKS, pdFALSE, pdTRUE, TEST_WAIT_TICKS );
}

/**
 * @brief With ticks since the time was read the task is placed for the ticks
 * that are left.
 */
void test_granular_locks_timer_wait_place_ticks_left( void )
{
    ( void ) prvStart();
    prvPlaceAndCheck( 3, TEST_WAIT_TICKS, pdFALSE, pdTRUE, TEST_WAIT_TICKS - 3 );
}

/**
 * @brief With as many ticks since the time was read as the wait the wake time
 * has passed and the task is not placed.
 */
void test_granular_locks_timer_wait_no_place_elapsed_equals_wait( void )
{
    ( void ) prvStart();
    prvPlaceAndCheck( TEST_WAIT_TICKS, TEST_WAIT_TICKS, pdFALSE, pdFALSE, 0 );
}

/**
 * @brief With more ticks since the time was read than the wait the task is not
 * placed.
 */
void test_granular_locks_timer_wait_no_place_elapsed_above_wait( void )
{
    ( void ) prvStart();
    prvPlaceAndCheck( TEST_WAIT_TICKS + 2, TEST_WAIT_TICKS, pdFALSE, pdFALSE, 0 );
}

/**
 * @brief A wait of 0 ticks with no tick since the time was read places the
 * task, as vTaskPlaceOnEventListRestricted() does.
 */
void test_granular_locks_timer_wait_place_zero_wait_no_tick_elapsed( void )
{
    ( void ) prvStart();
    prvPlaceAndCheck( 0, 0, pdFALSE, pdTRUE, 0 );
}

/**
 * @brief A tick count overflow between the time read and the placement counts
 * the ticks across the overflow, and places for the ticks that are left.
 */
void test_granular_locks_timer_wait_place_across_tick_overflow( void )
{
    ( void ) prvStart();
    TEST_ASSERT_TRUE( xTickCount < 3U );
    prvPlaceAndCheck( 3, TEST_WAIT_TICKS, pdFALSE, pdTRUE, TEST_WAIT_TICKS - 3 );
}

/**
 * @brief A tick count overflow that passes the wake time does not place the
 * task.
 */
void test_granular_locks_timer_wait_no_place_across_tick_overflow( void )
{
    ( void ) prvStart();
    TEST_ASSERT_TRUE( xTickCount < 3U );
    prvPlaceAndCheck( TEST_WAIT_TICKS + 1, TEST_WAIT_TICKS, pdFALSE, pdFALSE, 0 );
}

/**
 * @brief An indefinite wait places the task on the suspended list, also when
 * the given wait has passed.
 */
void test_granular_locks_timer_wait_place_indefinite( void )
{
    ( void ) prvStart();
    prvPlaceAndCheck( TEST_WAIT_TICKS + 2, portMAX_DELAY, pdTRUE, pdTRUE, 0 );
}

/**
 * @brief With a message waiting the task is not placed and does not yield,
 * and the queue and the scheduler are released.
 */
void test_granular_locks_timer_wait_queue_message_waiting( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    uint32_t ulValue = 1U;
    BaseType_t xCore = prvStart();
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    ( void ) xQueueSend( xQueue, &ulValue, 0 );
    ulYields = 0U;

    vQueueWaitForMessageRestrictedFromTime( xQueue, xTickCount, TEST_WAIT_TICKS, pdFALSE );

    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL_PTR( pxTCB, pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulYields );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cRxLock );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cTxLock );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

/**
 * @brief An empty queue places the task for the ticks that are left, and the
 * task yields once to block.
 */
void test_granular_locks_timer_wait_queue_placed_yields_once( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xCore = prvStart();
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    const TickType_t xTimeNow = ( TickType_t ) ( xTickCount - 4 );

    vQueueWaitForMessageRestrictedFromTime( xQueue, xTimeNow, TEST_WAIT_TICKS, pdFALSE );

    TEST_ASSERT_EQUAL_PTR( &( pxQueue->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL_UINT32( xTickCount + TEST_WAIT_TICKS - 4, listGET_LIST_ITEM_VALUE( &( pxTCB->xStateListItem ) ) );
    TEST_ASSERT_NOT_EQUAL( pxTCB, pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_EQUAL_UINT32( 1U, ulYields );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cRxLock );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cTxLock );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

/**
 * @brief A wait that has passed when the queue is locked does not place the
 * task, and the task does not yield.
 */
void test_granular_locks_timer_wait_queue_passed_no_yield( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    BaseType_t xCore = prvStart();
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    const TickType_t xTimeNow = ( TickType_t ) ( xTickCount - TEST_WAIT_TICKS );

    vQueueWaitForMessageRestrictedFromTime( xQueue, xTimeNow, TEST_WAIT_TICKS, pdFALSE );

    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL_PTR( pxTCB, pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulYields );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

/**
 * @brief When resuming the scheduler already yields, the placed task does not
 * yield a second time.
 *
 * The hook pends a yield in the suspension. The fakes of this suite yield at
 * every critical section exit with a yield pending, also in the suspension, so
 * the total is not the count of the wait's own yields. The resume switches the
 * task out, and a second yield of the wait would come after that.
 */
void test_granular_locks_timer_wait_queue_placed_already_yielded( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xCore = prvStart();
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    xHookQueue = xQueue;
    pxWaitingTCB = pxTCB;
    xWaitingCore = xCore;
    vGranularLocksSetDisableInterruptsHook( prvPendYieldWhileLockedHook );
    vQueueWaitForMessageRestrictedFromTime( xQueue, xTickCount, TEST_WAIT_TICKS, pdFALSE );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    TEST_ASSERT_EQUAL_PTR( &( pxQueue->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_NOT_EQUAL( pxTCB, pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulYieldsAfterSwitchOut );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

/**
 * @brief The wait that the timer task used before, in a suspension, takes the
 * timer queue lock after the kernel's, and the lock order check asserts. The
 * wait from the time read takes the queue lock first and does not.
 */
void test_granular_locks_timer_wait_lock_order( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );

    ( void ) prvStart();

    vTaskSuspendAll();
    vQueueWaitForMessageRestricted( xQueue, TEST_WAIT_TICKS, pdFALSE );
    TEST_ASSERT_NOT_EQUAL( 0U, ulAssertFailures );
    ( void ) xTaskResumeAll();
}
