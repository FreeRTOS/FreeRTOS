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
/*! @file granular_lock_isr_lock_rule_utest.c */

/* The rule for the locks that an interrupt can take. Inside a data group
 * critical section, which holds the data group's ISR lock with interrupts
 * masked, the kernel task lock must not be taken. An interrupt on a core that
 * holds the kernel task lock in a suspension could otherwise spin for the ISR
 * lock while its holder spins for the kernel task lock. The cases check the
 * mutex priority inheritance paths, which change ready lists and so need the
 * kernel task lock, and the stream buffer reset from an interrupt. */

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
#include "stream_buffer.h"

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

/* The stream buffer of the reset case. */
#define TEST_STREAM_BUFFER_SIZE      ( ( size_t ) 32 )
#define TEST_STREAM_BYTES            ( ( size_t ) 4 )

/* ===========================  EXTERN FUNCTIONS  =========================== */

extern void vFakePortYieldStubCallback( int cmock_num_calls );

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile TCB_t * pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern portSPINLOCK_TYPE xTaskSpinlock;
extern portSPINLOCK_TYPE xISRSpinlock;
extern UBaseType_t uxDataGroupCriticalNesting[ configNUMBER_OF_CORES ];
extern volatile BaseType_t xSchedulerSuspendedFromCore;

/* ===========================  STATIC VARIABLES  =========================== */

/* The holder as xTaskHandles[ 0 ], the waiters, then a task for every other
 * core. */
static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

static SemaphoreHandle_t xMutex = NULL;
static SemaphoreHandle_t xSecondMutex = NULL;
static StreamBufferHandle_t xStreamBuffer = NULL;

/* The failed assertions since the last reset, and those in tasks.c. */
static uint32_t ulAssertFailures = 0U;
static uint32_t ulTasksAssertFailures = 0U;

/* Whether prvEnterCriticalOnAssert() runs, and the failed assertions while it
 * runs. */
static BaseType_t xInAssertHook = pdFALSE;
static uint32_t ulRecursiveAsserts = 0U;

/* The queue whose ISR lock the rule hook watches, the kernel task lock takes
 * while the taking core holds that ISR lock, and all kernel task lock takes. */
static Queue_t * pxRuleQueue = NULL;
static uint32_t ulRuleBreaks = 0U;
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

/* The stream buffer ISR lock takes. */
static portSPINLOCK_TYPE * pxWatchedISRSpinlock = NULL;
static uint32_t ulWatchedISRSpinlockTakes = 0U;

/* The interrupt mask level of each simulated core, for the FromISR mask fakes
 * of this file. */
static UBaseType_t uxMaskLevel[ configNUMBER_OF_CORES ] = { 0U };

/* ============================  Unity Fixtures  ============================ */

static void prvCountAssertFailures( bool x,
                                    char * file,
                                    int line,
                                    int cmock_num_calls )
{
    ( void ) line;
    ( void ) cmock_num_calls;

    if( x == false )
    {
        ulAssertFailures++;

        if( strstr( file, "tasks.c" ) != NULL )
        {
            ulTasksAssertFailures++;
        }
    }
}

/* Counts a failed assertion, then enters and exits a kernel critical section,
 * as an assert function that prints does. A failed assertion inside that
 * section is counted as recursive and does not enter the section again. */
static void prvEnterCriticalOnAssert( bool x,
                                      char * file,
                                      int line,
                                      int cmock_num_calls )
{
    prvCountAssertFailures( x, file, line, cmock_num_calls );

    if( x == false )
    {
        if( xInAssertHook != pdFALSE )
        {
            ulRecursiveAsserts++;
        }
        else
        {
            xInAssertHook = pdTRUE;
            vTaskEnterCritical();
            vTaskExitCritical();
            xInAssertHook = pdFALSE;
        }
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
    if( pxSpinlock == &xTaskSpinlock )
    {
        ulTaskLockTakes++;

        if( ( pxRuleQueue != NULL ) &&
            ( pxRuleQueue->xISRSpinlock.uxLockCount != 0U ) &&
            ( pxRuleQueue->xISRSpinlock.xOwnerCore == xCoreID ) )
        {
            ulRuleBreaks++;
        }
    }

    if( ( pxWatchedISRSpinlock != NULL ) && ( pxSpinlock == pxWatchedISRSpinlock ) )
    {
        ulWatchedISRSpinlockTakes++;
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
    xStreamBuffer = NULL;
    ulAssertFailures = 0U;
    ulTasksAssertFailures = 0U;
    xInAssertHook = pdFALSE;
    ulRecursiveAsserts = 0U;
    pxRuleQueue = NULL;
    ulRuleBreaks = 0U;
    ulTaskLockTakes = 0U;
    pxHolderTCB = NULL;
    xHolderCore = -1;
    ulYieldsAtBase = 0U;
    pxAbortTCB = NULL;
    xAbortCore = -1;
    xAborted = pdFALSE;
    xWakeByTick = pdFALSE;
    pxWatchedISRSpinlock = NULL;
    ulWatchedISRSpinlockTakes = 0U;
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

    if( xStreamBuffer != NULL )
    {
        vStreamBufferDelete( xStreamBuffer );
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
 * priority without the kernel task lock in the mutex's critical section.
 *
 * The holder's core is asked to yield after the drop, and the waiter is woken.
 */
void test_granular_locks_isr_lock_rule_mutex_give_disinherits_outside_section( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY };

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( uxWaiters, 1U, 0U );

    prvBlockOnMutex( xTaskHandles[ 1 ], xMutex );
    TEST_ASSERT_EQUAL( TEST_HIGH_WAITER_PRIORITY, pxHolderTCB->uxPriority );

    pxRuleQueue = ( Queue_t * ) xMutex;
    ulYieldsAtBase = 0U;
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );

    TEST_ASSERT_EQUAL( 0U, ulRuleBreaks );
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
void test_granular_locks_isr_lock_rule_mutex_give_second_mutex_keeps_inherited( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY };

    xMutex = xSemaphoreCreateMutex();
    xSecondMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    TEST_ASSERT_NOT_NULL( xSecondMutex );
    prvStart( uxWaiters, 1U, 0U );
    TEST_ASSERT_EQUAL( 2U, pxHolderTCB->uxMutexesHeld );

    prvBlockOnMutex( xTaskHandles[ 1 ], xMutex );

    pxRuleQueue = ( Queue_t * ) xMutex;
    ulYieldsAtBase = 0U;
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );

    TEST_ASSERT_EQUAL( 0U, ulRuleBreaks );
    TEST_ASSERT_EQUAL( TEST_HIGH_WAITER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxHolderTCB->uxMutexesHeld );
    TEST_ASSERT_EQUAL( 0U, ulYieldsAtBase );
    prvAssertWoken( xTaskHandles[ 1 ] );

    pxRuleQueue = ( Queue_t * ) xSecondMutex;
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xSecondMutex ) );

    TEST_ASSERT_EQUAL( 0U, ulRuleBreaks );
    TEST_ASSERT_EQUAL( TEST_HOLDER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxHolderTCB->uxMutexesHeld );
    TEST_ASSERT_EQUAL( 1U, ulYieldsAtBase );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex give without an inherited priority takes no kernel task lock.
 */
void test_granular_locks_isr_lock_rule_mutex_give_no_inheritance( void )
{
    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( NULL, 0U, 0U );

    pxRuleQueue = ( Queue_t * ) xMutex;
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
 * lowers the holder to the highest priority that still waits, without the
 * kernel task lock in the mutex's critical section.
 */
void test_granular_locks_isr_lock_rule_mutex_take_timeout_disinherits_to_waiter( void )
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
    pxRuleQueue = ( Queue_t * ) xMutex;
    vSetCurrentCore( prvCoreOf( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( errQUEUE_EMPTY, xSemaphoreTake( xMutex, TEST_WAIT_TICKS ) );

    TEST_ASSERT_EQUAL( pdTRUE, xAborted );
    TEST_ASSERT_EQUAL( 0U, ulRuleBreaks );
    TEST_ASSERT_EQUAL( TEST_LOW_WAITER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL_PTR( pxHolderTCB, ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxAbortTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( &( ( ( Queue_t * ) xMutex )->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxLowWaiterTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex take whose block time passes in ticks, after it raised the
 * holder's priority, lowers the holder to the highest priority that still
 * waits, without the kernel task lock in the mutex's critical section.
 */
void test_granular_locks_isr_lock_rule_mutex_take_tick_timeout_disinherits_to_waiter( void )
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
    pxRuleQueue = ( Queue_t * ) xMutex;
    vSetCurrentCore( prvCoreOf( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( errQUEUE_EMPTY, xSemaphoreTake( xMutex, TEST_WAIT_TICKS ) );

    TEST_ASSERT_EQUAL( pdTRUE, xAborted );
    TEST_ASSERT_EQUAL( 0U, ulRuleBreaks );
    TEST_ASSERT_EQUAL( TEST_LOW_WAITER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL_PTR( pxHolderTCB, ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_EQUAL( &( ( ( Queue_t * ) xMutex )->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxLowWaiterTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A mutex take that times out after it raised the holder's priority,
 * with no other waiter, restores the holder's base priority.
 */
void test_granular_locks_isr_lock_rule_mutex_take_timeout_disinherits_to_base( void )
{
    const UBaseType_t uxWaiters[] = { TEST_HIGH_WAITER_PRIORITY };

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    prvStart( uxWaiters, 1U, 0U );

    pxAbortTCB = ( TCB_t * ) xTaskHandles[ 1 ];
    xAbortCore = prvCoreOf( xTaskHandles[ 2 ] );
    pxRuleQueue = ( Queue_t * ) xMutex;
    vSetCurrentCore( prvCoreOf( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( errQUEUE_EMPTY, xSemaphoreTake( xMutex, TEST_WAIT_TICKS ) );

    TEST_ASSERT_EQUAL( pdTRUE, xAborted );
    TEST_ASSERT_EQUAL( 0U, ulRuleBreaks );
    TEST_ASSERT_EQUAL( TEST_HOLDER_PRIORITY, pxHolderTCB->uxPriority );
    TEST_ASSERT_EQUAL_PTR( pxHolderTCB, ( ( Queue_t * ) xMutex )->u.xSemaphore.xMutexHolder );
    TEST_ASSERT_NULL( listLIST_ITEM_CONTAINER( &( pxAbortTCB->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief A stream buffer reset from an interrupt takes the stream buffer's ISR
 * lock, so that it excludes the send and receive critical sections.
 */
void test_granular_locks_isr_lock_rule_stream_buffer_reset_from_isr_takes_buffer_isr_lock( void )
{
    const uint8_t ucData[ TEST_STREAM_BYTES ] = { 1U, 2U, 3U, 4U };
    StreamBuffer_t * pxStreamBuffer;

    xStreamBuffer = xStreamBufferCreate( TEST_STREAM_BUFFER_SIZE, 1U );
    TEST_ASSERT_NOT_NULL( xStreamBuffer );
    pxStreamBuffer = ( StreamBuffer_t * ) xStreamBuffer;
    prvStart( NULL, 0U, 0U );

    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( TEST_STREAM_BYTES, xStreamBufferSend( xStreamBuffer, ucData, TEST_STREAM_BYTES, 0 ) );

    pxWatchedISRSpinlock = &( pxStreamBuffer->xISRSpinlock );
    TEST_ASSERT_EQUAL( pdPASS, xStreamBufferResetFromISR( xStreamBuffer ) );

    TEST_ASSERT_EQUAL( 1U, ulWatchedISRSpinlockTakes );
    TEST_ASSERT_EQUAL( 0U, xStreamBufferBytesAvailable( xStreamBuffer ) );
    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/* Creates xMutex and xSecondMutex, whose locks the assert cases take as two data
 * groups, and starts the scheduler. */
static void prvStartWithTwoDataGroups( void )
{
    xMutex = xSemaphoreCreateMutex();
    xSecondMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    TEST_ASSERT_NOT_NULL( xSecondMutex );
    prvStart( NULL, 0U, 0U );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xSecondMutex ) );
    ulAssertFailures = 0U;
    ulTasksAssertFailures = 0U;
}

/**
 * @brief The kernel critical section asserts inside a data group critical
 * section.
 */
void test_granular_locks_isr_lock_rule_assert_kernel_critical_in_data_group_critical( void )
{
    Queue_t * pxQueue;

    prvStartWithTwoDataGroups();
    pxQueue = ( Queue_t * ) xMutex;

    taskDATA_GROUP_ENTER_CRITICAL( &( pxQueue->xTaskSpinlock ), &( pxQueue->xISRSpinlock ) );
    TEST_ASSERT_EQUAL( 1U, uxDataGroupCriticalNesting[ xHolderCore ] );
    vTaskEnterCritical();
    vTaskExitCritical();
    taskDATA_GROUP_EXIT_CRITICAL( &( pxQueue->xTaskSpinlock ), &( pxQueue->xISRSpinlock ) );

    TEST_ASSERT_EQUAL( 1U, ulAssertFailures );
    TEST_ASSERT_EQUAL( 1U, ulTasksAssertFailures );
    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xHolderCore ] );
}

/**
 * @brief An assert function that enters a kernel critical section after the
 * check fails does not fail the check again, and the count of the data group
 * critical section is kept.
 */
void test_granular_locks_isr_lock_rule_assert_hook_enters_critical( void )
{
    Queue_t * pxQueue;

    prvStartWithTwoDataGroups();
    pxQueue = ( Queue_t * ) xMutex;
    vFakeAssert_StubWithCallback( prvEnterCriticalOnAssert );

    taskDATA_GROUP_ENTER_CRITICAL( &( pxQueue->xTaskSpinlock ), &( pxQueue->xISRSpinlock ) );
    vTaskEnterCritical();
    TEST_ASSERT_EQUAL( 1U, uxDataGroupCriticalNesting[ xHolderCore ] );
    vTaskExitCritical();
    taskDATA_GROUP_EXIT_CRITICAL( &( pxQueue->xTaskSpinlock ), &( pxQueue->xISRSpinlock ) );

    TEST_ASSERT_EQUAL( 0U, ulRecursiveAsserts );
    TEST_ASSERT_EQUAL( 1U, ulAssertFailures );
    TEST_ASSERT_EQUAL( 1U, ulTasksAssertFailures );
    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xHolderCore ] );
}

/**
 * @brief vTaskResetState() clears the data group critical section count of
 * every core and the core of the suspension, which a test that fails in a data
 * group critical section or in a suspension leaves behind.
 */
void test_granular_locks_isr_lock_rule_reset_state_clears_nesting( void )
{
    const BaseType_t xCore = configNUMBER_OF_CORES - 1;

    uxDataGroupCriticalNesting[ xCore ] = 1U;
    xSchedulerSuspendedFromCore = xCore;

    vTaskResetState();

    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xCore ] );
    TEST_ASSERT_EQUAL( -1, xSchedulerSuspendedFromCore );
}

/**
 * @brief The kernel critical section still asserts in the outer of two nested
 * data group critical sections after the inner one exits.
 */
void test_granular_locks_isr_lock_rule_assert_kernel_critical_after_inner_data_group_exit( void )
{
    Queue_t * pxOuter;
    Queue_t * pxInner;

    prvStartWithTwoDataGroups();
    pxOuter = ( Queue_t * ) xMutex;
    pxInner = ( Queue_t * ) xSecondMutex;

    taskDATA_GROUP_ENTER_CRITICAL( &( pxOuter->xTaskSpinlock ), &( pxOuter->xISRSpinlock ) );
    taskDATA_GROUP_ENTER_CRITICAL( &( pxInner->xTaskSpinlock ), &( pxInner->xISRSpinlock ) );
    TEST_ASSERT_EQUAL( 2U, uxDataGroupCriticalNesting[ xHolderCore ] );
    taskDATA_GROUP_EXIT_CRITICAL( &( pxInner->xTaskSpinlock ), &( pxInner->xISRSpinlock ) );
    vTaskEnterCritical();
    vTaskExitCritical();
    taskDATA_GROUP_EXIT_CRITICAL( &( pxOuter->xTaskSpinlock ), &( pxOuter->xISRSpinlock ) );

    TEST_ASSERT_EQUAL( 1U, ulAssertFailures );
    TEST_ASSERT_EQUAL( 1U, ulTasksAssertFailures );
    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xHolderCore ] );
}

/**
 * @brief The kernel critical section does not assert inside a data group lock,
 * which holds only the task lock with interrupts enabled.
 */
void test_granular_locks_isr_lock_rule_no_assert_kernel_critical_in_data_group_lock( void )
{
    Queue_t * pxQueue;

    prvStartWithTwoDataGroups();
    pxQueue = ( Queue_t * ) xMutex;

    taskDATA_GROUP_LOCK( &( pxQueue->xTaskSpinlock ) );
    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xHolderCore ] );
    vTaskEnterCritical();
    vTaskExitCritical();
    ( void ) taskDATA_GROUP_UNLOCK( &( pxQueue->xTaskSpinlock ) );

    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
}

/**
 * @brief The kernel ISR critical section does not assert inside a data group
 * critical section from an interrupt, and the section is counted.
 */
void test_granular_locks_isr_lock_rule_no_assert_kernel_isr_critical_in_data_group_critical_from_isr( void )
{
    Queue_t * pxQueue;
    UBaseType_t uxDataGroupStatus;
    UBaseType_t uxKernelStatus;

    prvStartWithTwoDataGroups();
    pxQueue = ( Queue_t * ) xMutex;

    taskDATA_GROUP_ENTER_CRITICAL_FROM_ISR( &( pxQueue->xISRSpinlock ), &uxDataGroupStatus );
    TEST_ASSERT_EQUAL( 1U, uxDataGroupCriticalNesting[ xHolderCore ] );
    uxKernelStatus = taskENTER_CRITICAL_FROM_ISR();
    taskEXIT_CRITICAL_FROM_ISR( uxKernelStatus );
    taskDATA_GROUP_EXIT_CRITICAL_FROM_ISR( uxDataGroupStatus, &( pxQueue->xISRSpinlock ) );

    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xHolderCore ] );
}

/**
 * @brief The kernel critical section does not assert after a data group
 * critical section exits.
 */
void test_granular_locks_isr_lock_rule_no_assert_kernel_critical_after_data_group_exit( void )
{
    Queue_t * pxQueue;

    prvStartWithTwoDataGroups();
    pxQueue = ( Queue_t * ) xMutex;

    taskDATA_GROUP_ENTER_CRITICAL( &( pxQueue->xTaskSpinlock ), &( pxQueue->xISRSpinlock ) );
    taskDATA_GROUP_EXIT_CRITICAL( &( pxQueue->xTaskSpinlock ), &( pxQueue->xISRSpinlock ) );
    vTaskEnterCritical();
    vTaskExitCritical();

    TEST_ASSERT_EQUAL( 0U, ulAssertFailures );
    TEST_ASSERT_EQUAL( 0U, uxDataGroupCriticalNesting[ xHolderCore ] );
}
