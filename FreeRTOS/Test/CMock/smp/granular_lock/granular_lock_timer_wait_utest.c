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

/* The values of queueLOCKED_UNMODIFIED and queueUNLOCKED in queue.c. */
#define TEST_QUEUE_LOCKED_UNMODIFIED    ( ( int8_t ) 0 )
#define TEST_QUEUE_UNLOCKED             ( ( int8_t ) -1 )

/* The wait of the cases, in ticks. */
#define TEST_WAIT_TICKS                 ( ( TickType_t ) 10 )

/* The tick count of the cases without a tick count overflow. */
#define TEST_TICK_COUNT                 ( ( TickType_t ) 100 )

/* The most failed assertions recorded. */
#define TEST_MAX_ASSERTS                16

/* ===========================  EXTERN FUNCTIONS  =========================== */

extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile TCB_t * pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern volatile TickType_t xTickCount;
extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern volatile UBaseType_t uxSchedulerSuspended;
extern List_t xSuspendedTaskList;
extern List_t xPendingReadyList;
extern List_t xTasksWaitingTermination;
extern portSPINLOCK_TYPE xTaskSpinlock;

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The failed assertions since the last reset, in any file, and the line and
 * whether the file is tasks.c of each of the first TEST_MAX_ASSERTS. */
static uint32_t ulAssertFailures = 0U;
static int lAssertLines[ TEST_MAX_ASSERTS ];
static BaseType_t xAssertInTasks[ TEST_MAX_ASSERTS ];

/* The explicit yields, portYIELD() and portYIELD_WITHIN_API(). */
static uint32_t ulYields = 0U;

/* The yields on the core of pxWaitingTCB after it was switched out. */
static TCB_t * pxWaitingTCB = NULL;
static BaseType_t xWaitingCore = -1;
static uint32_t ulYieldsAfterSwitchOut = 0U;

/* The queue of the interrupt hooks, and the core that sends from an
 * interrupt. */
static QueueHandle_t xHookQueue = NULL;
static BaseType_t xHookCalled = pdFALSE;
static BaseType_t xHookCore = -1;

/* The queue lock state that the record hook saw in the suspension. */
static BaseType_t xSawLockedInSuspension = pdFALSE;
static int8_t cLastRxLockInSuspension = TEST_QUEUE_UNLOCKED;

/* Whether prvDeferStateChangeHook() deletes the waiting task instead of
 * suspending it. */
static BaseType_t xHookDeletes = pdFALSE;

/* The interrupt mask level of each simulated core, for the FromISR mask fakes
 * of this file. */
static UBaseType_t uxMaskLevel[ configNUMBER_OF_CORES ] = { 0U };

/* ============================  Unity Fixtures  ============================ */

static void prvCountAssertFailures( bool x,
                                    char * file,
                                    int line,
                                    int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( x == false )
    {
        if( ulAssertFailures < TEST_MAX_ASSERTS )
        {
            lAssertLines[ ulAssertFailures ] = line;
            xAssertInTasks[ ulAssertFailures ] = ( strstr( file, "tasks.c" ) != NULL ) ? pdTRUE : pdFALSE;
        }

        ulAssertFailures++;
    }
}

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
    memset( uxMaskLevel, 0, sizeof( uxMaskLevel ) );
    ulFakePortSetInterruptMaskFromISR_Stub( prvSetInterruptMaskFromISR );
    vFakePortClearInterruptMaskFromISR_Stub( prvClearInterruptMaskFromISR );
    ulAssertFailures = 0U;
    ulYields = 0U;
    xHookQueue = NULL;
    xHookCalled = pdFALSE;
    xHookCore = -1;
    xSawLockedInSuspension = pdFALSE;
    cLastRxLockInSuspension = TEST_QUEUE_UNLOCKED;
    xHookDeletes = pdFALSE;
    pxWaitingTCB = NULL;
    xWaitingCore = -1;
    ulYieldsAfterSwitchOut = 0U;
}

/*! called after each testcase */
void tearDown( void )
{
    vGranularLocksSetDisableInterruptsHook( NULL );
    vGranularLocksSetGetSpinlockHook( NULL );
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

/* Starts the scheduler with one task on every core, sets the tick count to
 * xTickCountStart, makes the core of the first task the current core and
 * returns it. Nothing in this suite moves the tick count. */
static BaseType_t prvStart( TickType_t xTickCountStart )
{
    uint32_t i;
    BaseType_t xCore;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();
    xTickCount = xTickCountStart;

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

/* At every interrupt disable in a suspension, records the lock state of
 * xHookQueue. The last one in the suspension is the kernel critical section of
 * xTaskResumeAll(), before the suspension ends. */
static void prvRecordRxLockHook( void )
{
    Queue_t * pxQueue = ( Queue_t * ) xHookQueue;

    if( uxSchedulerSuspended != 0U )
    {
        cLastRxLockInSuspension = pxQueue->cRxLock;

        if( pxQueue->cRxLock != TEST_QUEUE_UNLOCKED )
        {
            xSawLockedInSuspension = pdTRUE;
        }
    }
}

/* At the first interrupt disable in a suspension with xHookQueue locked and
 * the running task of the core waiting on it, sends an item to the queue from
 * an interrupt on xHookCore. The queue is locked, so the interrupt only counts
 * the item, and the unlock removes the waiting task. */
static void prvSendFromISRAfterPlacementHook( void )
{
    Queue_t * pxQueue = ( Queue_t * ) xHookQueue;
    const BaseType_t xCallingCore = ( BaseType_t ) portGET_CORE_ID();
    BaseType_t xWoken = pdFALSE;
    uint32_t ulValue = 1U;

    if( ( xHookCalled == pdFALSE ) && ( uxSchedulerSuspended != 0U ) &&
        ( pxQueue->cTxLock == TEST_QUEUE_LOCKED_UNMODIFIED ) &&
        ( listLIST_ITEM_CONTAINER( &( pxCurrentTCBs[ xCallingCore ]->xEventListItem ) ) == &( pxQueue->xTasksWaitingToReceive ) ) )
    {
        xHookCalled = pdTRUE;
        vSetCurrentCore( xHookCore );
        TEST_ASSERT_EQUAL( pdPASS, xQueueSendFromISR( xHookQueue, &ulValue, &xWoken ) );
        TEST_ASSERT_EQUAL( pdFALSE, xWoken );
        TEST_ASSERT_EQUAL( TEST_QUEUE_LOCKED_UNMODIFIED + 1, pxQueue->cTxLock );
        vSetCurrentCore( xCallingCore );
    }
}

/* When the core of pxWaitingTCB is about to take the kernel task lock with
 * xHookQueue locked and the scheduler not suspended, which the wait does in
 * vTaskSuspendAll(), suspends or deletes pxWaitingTCB from xHookCore. The queue lock
 * disables preemption of the task, so the state change is deferred until
 * preemption is enabled again. */
static void prvDeferStateChangeHook( BaseType_t xCoreID,
                                     portSPINLOCK_TYPE * pxSpinlock )
{
    Queue_t * pxQueue = ( Queue_t * ) xHookQueue;

    if( ( xHookCalled == pdFALSE ) && ( pxSpinlock == &xTaskSpinlock ) &&
        ( xCoreID == xWaitingCore ) && ( uxSchedulerSuspended == 0U ) &&
        ( pxQueue->cRxLock != TEST_QUEUE_UNLOCKED ) )
    {
        xHookCalled = pdTRUE;
        TEST_ASSERT_NOT_EQUAL( 0U, pxWaitingTCB->uxPreemptionDisable );
        vSetCurrentCore( xHookCore );

        if( xHookDeletes != pdFALSE )
        {
            vTaskDelete( pxWaitingTCB );
        }
        else
        {
            vTaskSuspend( pxWaitingTCB );
        }

        TEST_ASSERT_NOT_EQUAL( 0U, pxWaitingTCB->uxDeferredStateChange );
        TEST_ASSERT_EQUAL_PTR( pxWaitingTCB, pxCurrentTCBs[ xCoreID ] );
        vSetCurrentCore( xCoreID );
    }
}

/* Runs the wait on an empty queue with prvDeferStateChangeHook(), and checks
 * that the wait ends with the deferred state change done, with the scheduler
 * running, the queue unlocked and no failed assertion. */
static void prvWaitWithDeferredStateChange( BaseType_t xDeletes )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xCore = prvStart( TEST_TICK_COUNT );
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];

    xHookQueue = xQueue;
    xHookCore = ( xCore + 1 ) % configNUMBER_OF_CORES;
    xHookDeletes = xDeletes;
    pxWaitingTCB = pxTCB;
    xWaitingCore = xCore;
    vGranularLocksSetGetSpinlockHook( prvDeferStateChangeHook );
    vQueueWaitForMessageRestrictedFromTime( xQueue, xTickCount, TEST_WAIT_TICKS, pdFALSE );
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );

    /* A failure here reports the line of the first failed assertion. */
    TEST_ASSERT_EQUAL_INT( 0, ( ulAssertFailures != 0U ) ? lAssertLines[ 0 ] : 0 );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cRxLock );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cTxLock );
    TEST_ASSERT_NOT_EQUAL( pxTCB, pxCurrentTCBs[ xCore ] );
    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, pxTCB->uxPreemptionDisable );

    if( xDeletes != pdFALSE )
    {
        TEST_ASSERT_EQUAL_PTR( &xTasksWaitingTermination, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
    }
    else
    {
        TEST_ASSERT_EQUAL_PTR( &xSuspendedTaskList, listLIST_ITEM_CONTAINER( &( pxTCB->xStateListItem ) ) );
        TEST_ASSERT_EQUAL( 0U, pxTCB->uxDeferredStateChange );
    }
}

/* Returns pdTRUE if the failed assertion i was in tasks.c on one of the
 * lines lLines[ 0 .. uxLines - 1 ]. */
static BaseType_t prvAssertOnLines( uint32_t i,
                                    const int * lLines,
                                    UBaseType_t uxLines )
{
    UBaseType_t j;

    for( j = 0; j < uxLines; j++ )
    {
        if( ( xAssertInTasks[ i ] != pdFALSE ) && ( lAssertLines[ i ] == lLines[ j ] ) )
        {
            return pdTRUE;
        }
    }

    return pdFALSE;
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief With no tick since the time was read the task is placed for the
 * whole wait.
 */
void test_granular_locks_timer_wait_place_no_tick_elapsed( void )
{
    ( void ) prvStart( TEST_TICK_COUNT );
    prvPlaceAndCheck( 0, TEST_WAIT_TICKS, pdFALSE, pdTRUE, TEST_WAIT_TICKS );
}

/**
 * @brief With ticks since the time was read the task is placed for the ticks
 * that are left.
 */
void test_granular_locks_timer_wait_place_ticks_left( void )
{
    ( void ) prvStart( TEST_TICK_COUNT );
    prvPlaceAndCheck( 3, TEST_WAIT_TICKS, pdFALSE, pdTRUE, TEST_WAIT_TICKS - 3 );
}

/**
 * @brief With as many ticks since the time was read as the wait the wake time
 * has passed and the task is not placed.
 */
void test_granular_locks_timer_wait_no_place_elapsed_equals_wait( void )
{
    ( void ) prvStart( TEST_TICK_COUNT );
    prvPlaceAndCheck( TEST_WAIT_TICKS, TEST_WAIT_TICKS, pdFALSE, pdFALSE, 0 );
}

/**
 * @brief With more ticks since the time was read than the wait the task is not
 * placed.
 */
void test_granular_locks_timer_wait_no_place_elapsed_above_wait( void )
{
    ( void ) prvStart( TEST_TICK_COUNT );
    prvPlaceAndCheck( TEST_WAIT_TICKS + 2, TEST_WAIT_TICKS, pdFALSE, pdFALSE, 0 );
}

/**
 * @brief A wait of 0 ticks with no tick since the time was read places the
 * task, as vTaskPlaceOnEventListRestricted() does.
 */
void test_granular_locks_timer_wait_place_zero_wait_no_tick_elapsed( void )
{
    ( void ) prvStart( TEST_TICK_COUNT );
    prvPlaceAndCheck( 0, 0, pdFALSE, pdTRUE, 0 );
}

/**
 * @brief A tick count overflow between the time read and the placement counts
 * the ticks across the overflow, and places for the ticks that are left.
 */
void test_granular_locks_timer_wait_place_across_tick_overflow( void )
{
    ( void ) prvStart( 0 );
    prvPlaceAndCheck( 3, TEST_WAIT_TICKS, pdFALSE, pdTRUE, TEST_WAIT_TICKS - 3 );
}

/**
 * @brief A tick count overflow that passes the wake time does not place the
 * task.
 */
void test_granular_locks_timer_wait_no_place_across_tick_overflow( void )
{
    ( void ) prvStart( 0 );
    prvPlaceAndCheck( TEST_WAIT_TICKS + 1, TEST_WAIT_TICKS, pdFALSE, pdFALSE, 0 );
}

/**
 * @brief An indefinite wait places the task on the suspended list, also when
 * the given wait has passed. The timer task passes an indefinite wait with the
 * wait of an empty list, which is not portMAX_DELAY.
 */
void test_granular_locks_timer_wait_place_indefinite( void )
{
    ( void ) prvStart( TEST_TICK_COUNT );
    prvPlaceAndCheck( TEST_WAIT_TICKS + 2, TEST_WAIT_TICKS, pdTRUE, pdTRUE, 0 );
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
    BaseType_t xCore = prvStart( TEST_TICK_COUNT );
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
    BaseType_t xCore = prvStart( TEST_TICK_COUNT );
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
    BaseType_t xCore = prvStart( TEST_TICK_COUNT );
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
    BaseType_t xCore = prvStart( TEST_TICK_COUNT );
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
 * @brief The queue is unlocked before the scheduler is resumed, so that a task
 * that waits for the queue lock does not also wait for the resume.
 */
void test_granular_locks_timer_wait_queue_unlocked_before_resume( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );

    ( void ) prvStart( TEST_TICK_COUNT );

    xHookQueue = xQueue;
    vGranularLocksSetDisableInterruptsHook( prvRecordRxLockHook );
    vQueueWaitForMessageRestrictedFromTime( xQueue, xTickCount, TEST_WAIT_TICKS, pdFALSE );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xSawLockedInSuspension );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, cLastRxLockInSuspension );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

/**
 * @brief An item that an interrupt sends while the queue is locked after the
 * placement wakes the task. The unlock in the suspension removes it from the
 * event list, and the resume makes it ready.
 */
void test_granular_locks_timer_wait_queue_isr_send_after_placement( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    Queue_t * pxQueue = ( Queue_t * ) xQueue;
    BaseType_t xCore = prvStart( TEST_TICK_COUNT );
    TCB_t * pxTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    eTaskState eState;

    xHookQueue = xQueue;
    xHookCore = ( xCore + 1 ) % configNUMBER_OF_CORES;
    vGranularLocksSetDisableInterruptsHook( prvSendFromISRAfterPlacementHook );
    vQueueWaitForMessageRestrictedFromTime( xQueue, xTickCount, TEST_WAIT_TICKS, pdFALSE );
    vGranularLocksSetDisableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xHookCalled );
    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxTCB->xEventListItem ) ) );
    eState = eTaskGetState( xTaskHandles[ 0 ] );
    TEST_ASSERT_TRUE( ( eState == eRunning ) || ( eState == eReady ) );
    TEST_ASSERT_EQUAL( 0U, listCURRENT_LIST_LENGTH( &xPendingReadyList ) );
    TEST_ASSERT_EQUAL( 1U, uxQueueMessagesWaiting( xQueue ) );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cRxLock );
    TEST_ASSERT_EQUAL( TEST_QUEUE_UNLOCKED, pxQueue->cTxLock );
    TEST_ASSERT_EQUAL( 0U, uxSchedulerSuspended );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

/**
 * @brief A suspension of the task that another core requests while the queue
 * is locked is deferred, and the wait does it after the scheduler is resumed.
 */
void test_granular_locks_timer_wait_queue_deferred_suspension( void )
{
    prvWaitWithDeferredStateChange( pdFALSE );
}

/**
 * @brief A deletion of the task that another core requests while the queue is
 * locked is deferred, and the wait does it after the scheduler is resumed.
 */
void test_granular_locks_timer_wait_queue_deferred_deletion( void )
{
    prvWaitWithDeferredStateChange( pdTRUE );
}

/**
 * @brief The wait that the timer task used before, in a suspension, takes the
 * timer queue lock after the kernel's, and the lock order check asserts. The
 * wait from the time read takes the queue lock first and does not.
 *
 * The lines of the check are taken from a data group lock and a data group
 * critical section in a suspension, and every assert of the old wait must be
 * on one of them.
 */
void test_granular_locks_timer_wait_lock_order( void )
{
    portSPINLOCK_TYPE xLockA = portINIT_SPINLOCK_STATIC;
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    QueueHandle_t xOtherQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    uint32_t ulValue = 1U;
    int lCheckLines[ 2 ];
    uint32_t i;

    ( void ) prvStart( TEST_TICK_COUNT );

    vTaskSuspendAll();
    taskDATA_GROUP_LOCK( &xLockA );
    TEST_ASSERT_EQUAL_UINT32( 1U, ulAssertFailures );
    ( void ) taskDATA_GROUP_UNLOCK( &xLockA );
    ( void ) xQueueSend( xOtherQueue, &ulValue, 0 );
    TEST_ASSERT_TRUE( ulAssertFailures >= 2U );
    ( void ) xTaskResumeAll();
    TEST_ASSERT_TRUE( ulAssertFailures <= TEST_MAX_ASSERTS );
    TEST_ASSERT_EQUAL( pdTRUE, xAssertInTasks[ 0 ] );
    TEST_ASSERT_EQUAL( pdTRUE, xAssertInTasks[ 1 ] );
    lCheckLines[ 0 ] = lAssertLines[ 0 ];
    lCheckLines[ 1 ] = lAssertLines[ 1 ];
    TEST_ASSERT_NOT_EQUAL( lCheckLines[ 0 ], lCheckLines[ 1 ] );

    for( i = 1; i < ulAssertFailures; i++ )
    {
        TEST_ASSERT_TRUE( prvAssertOnLines( i, lCheckLines, 2 ) );
    }

    ulAssertFailures = 0U;
    vTaskSuspendAll();
    vQueueWaitForMessageRestricted( xQueue, TEST_WAIT_TICKS, pdFALSE );
    TEST_ASSERT_NOT_EQUAL( 0U, ulAssertFailures );
    TEST_ASSERT_TRUE( ulAssertFailures <= TEST_MAX_ASSERTS );

    for( i = 0; i < ulAssertFailures; i++ )
    {
        TEST_ASSERT_TRUE( prvAssertOnLines( i, lCheckLines, 2 ) );
    }

    ( void ) xTaskResumeAll();
}
