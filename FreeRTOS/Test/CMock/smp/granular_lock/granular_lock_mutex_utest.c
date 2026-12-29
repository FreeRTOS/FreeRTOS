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
/*! @file granular_lock_mutex_utest.c */

/* The priority of a mutex holder with granular locks. The kernel changes it in
 * the kernel critical section, inside the lock or the critical section of the
 * mutex's queue. The cases check the give, the take that times out, and that a
 * give without an inherited priority takes no kernel task lock. */

/* C runtime includes. */
#include <stdlib.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

/* Task includes */
#include "FreeRTOS.h"
#include "FreeRTOSConfig.h"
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

/* The priorities of the mutex holder and of the waiters. */
#define TEST_HOLDER_PRIORITY         ( 1U )
#define TEST_LOW_WAITER_PRIORITY     ( 2U )
#define TEST_HIGH_WAITER_PRIORITY    ( 3U )

/* The block time of the mutex take that times out. */
#define TEST_WAIT_TICKS              ( ( TickType_t ) 10 )

/* ===========================  EXTERN FUNCTIONS  =========================== */

extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  EXTERN VARIABLES  =========================== */

extern TCB_t * volatile pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern portSPINLOCK_TYPE xTaskSpinlock;
extern portSPINLOCK_TYPE xISRSpinlock;

/* ===========================  STATIC VARIABLES  =========================== */

/* The holder as xTaskHandles[ 0 ], the waiters, then a task for every other
 * core. */
static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

static SemaphoreHandle_t xMutex = NULL;
static SemaphoreHandle_t xSecondMutex = NULL;

/* The failed assertions since the last reset. */
static uint32_t ulAssertFailures = 0U;

/* The takes of the kernel task lock. */
static uint32_t ulTaskLockTakes = 0U;

/* The holder, its core, and the yields of that core asked for while the
 * holder runs at its base priority. */
static TCB_t * pxHolderTCB = NULL;
static BaseType_t xHolderCore = -1;
static uint32_t ulYieldsAtBase = 0U;

/* The task whose blocking take is ended from another core, by a delay abort or,
 * with xWakeByTick, by the ticks of its block time. */
static TCB_t * pxAbortTCB = NULL;
static BaseType_t xAbortCore = -1;
static BaseType_t xAborted = pdFALSE;
static BaseType_t xWakeByTick = pdFALSE;

/* The interrupt mask level of each simulated core, for the FromISR mask fakes
 * of this file. */
static UBaseType_t uxMaskLevel[ configNUMBER_OF_CORES ] = { 0U };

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

static void prvSpinlockHook( BaseType_t xCoreID,
                             portSPINLOCK_TYPE * pxSpinlock )
{
    ( void ) xCoreID;

    if( pxSpinlock == &xTaskSpinlock )
    {
        ulTaskLockTakes++;
    }
}

static void prvCountYieldAtBase( BaseType_t xCoreID )
{
    if( ( pxHolderTCB != NULL ) && ( xCoreID == xHolderCore ) &&
        ( pxHolderTCB->uxPriority == pxHolderTCB->uxBasePriority ) )
    {
        ulYieldsAtBase++;
    }
}

static void prvYieldCoreHook( BaseType_t xCoreID )
{
    prvCountYieldAtBase( xCoreID );
}

/* A yield of the calling core. While pxAbortTCB waits on its event list and
 * the calling core holds no kernel lock, the yield switches it out, another
 * core aborts its delay or counts the ticks of its block time, and the calling
 * core runs it again. */
static void prvYield( int cmock_num_calls )
{
    const BaseType_t xCore = ( BaseType_t ) portGET_CORE_ID();

    prvCountYieldAtBase( xCore );

    vFakePortYieldStubCallback( cmock_num_calls );

    if( ( pxAbortTCB != NULL ) && ( xAborted == pdFALSE ) &&
        ( xTaskSpinlock.uxLockCount == 0U ) && ( xISRSpinlock.uxLockCount == 0U ) &&
        ( listLIST_ITEM_CONTAINER( &( pxAbortTCB->xEventListItem ) ) != NULL ) )
    {
        xAborted = pdTRUE;
        vSetCurrentCore( xAbortCore );

        if( xWakeByTick != pdFALSE )
        {
            TickType_t xTick;

            for( xTick = 0; xTick < TEST_WAIT_TICKS; xTick++ )
            {
                ( void ) xTaskIncrementTick();
            }

            TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxAbortTCB->xEventListItem ) ) );
            TEST_ASSERT_EQUAL( pdFALSE, pxAbortTCB->ucDelayAborted );
        }
        else
        {
            TEST_ASSERT_EQUAL( pdPASS, xTaskAbortDelay( pxAbortTCB ) );
        }

        vSetCurrentCore( xCore );

        if( pxCurrentTCBs[ xCore ] != pxAbortTCB )
        {
            vTaskSwitchContext( xCore );
        }

        TEST_ASSERT_EQUAL_PTR( pxAbortTCB, pxCurrentTCBs[ xCore ] );
    }
}

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    vFakeAssert_StubWithCallback( prvCountAssertFailures );
    vFakePortAssertIfInterruptPriorityInvalid_Ignore();
    vFakePortYield_StubWithCallback( prvYield );
    vFakePortYieldWithinAPI_Stub( prvYield );
    vGranularLocksSetGetSpinlockHook( prvSpinlockHook );
    vGranularLocksSetYieldCoreHook( prvYieldCoreHook );
    memset( uxMaskLevel, 0, sizeof( uxMaskLevel ) );
    ulFakePortSetInterruptMaskFromISR_Stub( prvSetInterruptMaskFromISR );
    vFakePortClearInterruptMaskFromISR_Stub( prvClearInterruptMaskFromISR );
    memset( xTaskHandles, 0, sizeof( xTaskHandles ) );
    xMutex = NULL;
    xSecondMutex = NULL;
    ulAssertFailures = 0U;
    ulTaskLockTakes = 0U;
    pxHolderTCB = NULL;
    xHolderCore = -1;
    ulYieldsAtBase = 0U;
    pxAbortTCB = NULL;
    xAbortCore = -1;
    xAborted = pdFALSE;
    xWakeByTick = pdFALSE;
}

/*! called after each testcase */
void tearDown( void )
{
    granularLocksTearDown();

    if( xMutex != NULL )
    {
        vSemaphoreDelete( xMutex );
    }

    if( xSecondMutex != NULL )
    {
        vSemaphoreDelete( xSecondMutex );
    }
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

static BaseType_t prvCoreOf( TaskHandle_t xTask )
{
    BaseType_t xCore = ( ( TCB_t * ) xTask )->xTaskRunState;

    TEST_ASSERT_TRUE( ( xCore >= 0 ) && ( xCore < configNUMBER_OF_CORES ) );

    return xCore;
}

/* Creates the holder as xTaskHandles[ 0 ], a task of every priority in
 * puxWaiterPriorities as xTaskHandles[ 1 ] onwards, and a task of the holder's
 * priority for every other core but the timer task's and ulSpare more, starts
 * the scheduler, and makes the holder take xMutex and xSecondMutex, if they
 * exist. Every core then runs a task and ulSpare tasks are ready. The
 * cores that the first ulSpare blocking waiters leave run a spare task, and the
 * core that the next waiter leaves runs its idle task. So that core is the one
 * that the waiter runs on again when its delay is aborted. */
static void prvStart( const UBaseType_t * puxWaiterPriorities,
                      uint32_t ulWaiters,
                      uint32_t ulSpare )
{
    uint32_t i;

    xTaskCreate( vSmpTestTask, "Holder", configMINIMAL_STACK_SIZE, NULL, TEST_HOLDER_PRIORITY, &xTaskHandles[ 0 ] );

    for( i = 0; i < ulWaiters; i++ )
    {
        xTaskCreate( vSmpTestTask, "Waiter", configMINIMAL_STACK_SIZE, NULL, puxWaiterPriorities[ i ], &xTaskHandles[ i + 1U ] );
    }

    for( i = ulWaiters + 1U; i < ( configNUMBER_OF_CORES - 1U + ulSpare ); i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, TEST_HOLDER_PRIORITY, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxHolderTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xHolderCore = prvCoreOf( xTaskHandles[ 0 ] );

    vSetCurrentCore( xHolderCore );

    if( xMutex != NULL )
    {
        TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutex, 0 ) );
    }

    if( xSecondMutex != NULL )
    {
        TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xSecondMutex, 0 ) );
    }
}

/* The running task of xCore blocks on xMutexToWait as xQueueSemaphoreTake()
 * does. It raises the holder's priority under the mutex's lock, then waits on
 * the list of the tasks waiting to receive. */
static void prvBlockOnMutex( TaskHandle_t xTask,
                             SemaphoreHandle_t xMutexToWait )
{
    Queue_t * pxQueue = ( Queue_t * ) xMutexToWait;

    vSetCurrentCore( prvCoreOf( xTask ) );
    taskDATA_GROUP_LOCK( &( pxQueue->xTaskSpinlock ) );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( pxQueue->u.xSemaphore.xMutexHolder ) );
    vTaskPlaceOnEventList( &( pxQueue->xTasksWaitingToReceive ), portMAX_DELAY );
    ( void ) taskDATA_GROUP_UNLOCK( &( pxQueue->xTaskSpinlock ) );
    portYIELD_WITHIN_API();

    TEST_ASSERT_EQUAL( &( pxQueue->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( ( ( TCB_t * ) xTask )->xEventListItem ) ) );
}

static void prvAssertWoken( TaskHandle_t xTask )
{
    eTaskState eState = eTaskGetState( xTask );

    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( ( ( TCB_t * ) xTask )->xEventListItem ) ) );
    TEST_ASSERT_TRUE( ( eState == eRunning ) || ( eState == eReady ) );
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief A mutex give by a holder with an inherited priority restores the base
 * priority.
 *
 * The holder's core is asked to yield after the drop, and the waiter is woken.
 */
void test_granular_locks_mutex_give_disinherits( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY };

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( uxWaiters, 1U, 0U );

    prvBlockOnMutex( xTaskHandles[ 1 ], xMutex );
    TEST_ASSERT_EQUAL( TEST_HIGH_WAITER_PRIORITY, pxHolderTCB->uxPriority );

    ulYieldsAtBase = 0U;
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );

    TEST_ASSERT_EQUAL( TEST_HOLDER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxHolderTCB->uxMutexesHeld );
    TEST_ASSERT_NULL( ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_EQUAL( 1U, ulYieldsAtBase );
    prvAssertWoken( xTaskHandles[ 1 ] );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A holder that still holds another mutex keeps its inherited priority
 * after the give of the mutex it inherited through, and drops to its base
 * priority at the give of the last mutex.
 */
void test_granular_locks_mutex_give_second_mutex_keeps_inherited( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY };

    xMutex = xSemaphoreCreateMutex();
    xSecondMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    TEST_ASSERT_NOT_NULL( xSecondMutex );
    prvStart( uxWaiters, 1U, 0U );
    TEST_ASSERT_EQUAL( 2U, pxHolderTCB->uxMutexesHeld );

    prvBlockOnMutex( xTaskHandles[ 1 ], xMutex );

    ulYieldsAtBase = 0U;
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );

    TEST_ASSERT_EQUAL( TEST_HIGH_WAITER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxHolderTCB->uxMutexesHeld );
    TEST_ASSERT_EQUAL( 0U, ulYieldsAtBase );
    prvAssertWoken( xTaskHandles[ 1 ] );

    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xSecondMutex ) );

    TEST_ASSERT_EQUAL( TEST_HOLDER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxHolderTCB->uxMutexesHeld );
    TEST_ASSERT_EQUAL( 1U, ulYieldsAtBase );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex give without an inherited priority takes no kernel task lock.
 */
void test_granular_locks_mutex_give_no_inheritance( void )
{
    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( NULL, 0U, 0U );

    ulTaskLockTakes = 0U;
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );

    TEST_ASSERT_EQUAL( 0U, ulTaskLockTakes );
    TEST_ASSERT_EQUAL( TEST_HOLDER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxHolderTCB->uxMutexesHeld );
    TEST_ASSERT_NULL( ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex take that times out after it raised the holder's priority
 * lowers the holder to the highest priority that still waits.
 */
void test_granular_locks_mutex_take_timeout_disinherits_to_waiter( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY, TEST_LOW_WAITER_PRIORITY };
    TCB_t * pxLowWaiterTCB;

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( uxWaiters, 2U, 1U );
    pxLowWaiterTCB = ( TCB_t * ) xTaskHandles[ 2 ];

    prvBlockOnMutex( xTaskHandles[ 2 ], xMutex );
    TEST_ASSERT_EQUAL( TEST_LOW_WAITER_PRIORITY, pxHolderTCB->uxPriority );

    pxAbortTCB = ( TCB_t * ) xTaskHandles[ 1 ];
    xAbortCore = prvCoreOf( xTaskHandles[ 3 ] );
    vSetCurrentCore( prvCoreOf( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( errQUEUE_EMPTY, xSemaphoreTake( xMutex, TEST_WAIT_TICKS ) );

    TEST_ASSERT_EQUAL( pdTRUE, xAborted );
    TEST_ASSERT_EQUAL( TEST_LOW_WAITER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL_PTR( pxHolderTCB, ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxAbortTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( &( ( ( Queue_t * ) xMutex )->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxLowWaiterTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex take whose block time passes in ticks, after it raised the
 * holder's priority, lowers the holder to the highest priority that still
 * waits.
 */
void test_granular_locks_mutex_take_tick_timeout_disinherits_to_waiter( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY, TEST_LOW_WAITER_PRIORITY };
    TCB_t * pxLowWaiterTCB;

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( uxWaiters, 2U, 1U );
    pxLowWaiterTCB = ( TCB_t * ) xTaskHandles[ 2 ];

    prvBlockOnMutex( xTaskHandles[ 2 ], xMutex );
    TEST_ASSERT_EQUAL( TEST_LOW_WAITER_PRIORITY, pxHolderTCB->uxPriority );

    pxAbortTCB = ( TCB_t * ) xTaskHandles[ 1 ];
    xAbortCore = prvCoreOf( xTaskHandles[ 3 ] );
    xWakeByTick = pdTRUE;
    vSetCurrentCore( prvCoreOf( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( errQUEUE_EMPTY, xSemaphoreTake( xMutex, TEST_WAIT_TICKS ) );

    TEST_ASSERT_EQUAL( pdTRUE, xAborted );
    TEST_ASSERT_EQUAL( TEST_LOW_WAITER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL_PTR( pxHolderTCB, ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_EQUAL( &( ( ( Queue_t * ) xMutex )->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxLowWaiterTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex take that times out after it raised the holder's priority,
 * with no other waiter, restores the holder's base priority.
 */
void test_granular_locks_mutex_take_timeout_disinherits_to_base( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY };

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( uxWaiters, 1U, 0U );

    pxAbortTCB = ( TCB_t * ) xTaskHandles[ 1 ];
    xAbortCore = prvCoreOf( xTaskHandles[ 2 ] );
    vSetCurrentCore( prvCoreOf( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( errQUEUE_EMPTY, xSemaphoreTake( xMutex, TEST_WAIT_TICKS ) );

    TEST_ASSERT_EQUAL( pdTRUE, xAborted );
    TEST_ASSERT_EQUAL( TEST_HOLDER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL_PTR( pxHolderTCB, ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxAbortTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}
