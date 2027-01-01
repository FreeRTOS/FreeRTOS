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
/*! @file covg_granular_lock_runstate_utest.c */

/*
 * Path tests for the loops that service a yield requested of a task when it
 * enters a TCB critical section, a data group critical section or a data group
 * lock. Each loop releases its locks and enables interrupts (or preemption) so
 * that the pending yield is taken, then takes the locks again.
 *
 * The CMock port performs a pending core yield at once when interrupts are
 * enabled, and the kernel function then continues on the simulated core as if
 * the task still ran. On hardware the task resumes that code only when it runs
 * again. So these tests assert the sequence only up to and including the point
 * where the yield can be taken. A hook at that point sets the run state of the
 * task back to its core, as it is when the task runs again, which ends the
 * loop. Nothing after that point is asserted.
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

/* The number of loop passes after which a loop that does not end is stopped. */
#define TEST_LOOP_BOUND                 100U

/* ===========================  EXTERN VARIABLES  =========================== */

extern uint32_t xPortCriticalNestingCount[ configNUMBER_OF_CORES ];
extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern portSPINLOCK_TYPE xTaskSpinlock;
extern portSPINLOCK_TYPE xISRSpinlock;

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };
static TCB_t * pxTestTCB = NULL;
static BaseType_t xTaskCore = -1;

/* The spinlocks of a test data group. */
static portSPINLOCK_TYPE xDataGroupTaskSpinlock = portINIT_SPINLOCK_STATIC;
static portSPINLOCK_TYPE xDataGroupISRSpinlock = portINIT_SPINLOCK_STATIC;

/* The spinlock at which the hook marks the task to yield, and what the hooks
 * saw when the yield could be taken. */
static portSPINLOCK_TYPE * pxMarkAtSpinlock = NULL;
static BaseType_t xMarked = pdFALSE;
static BaseType_t xYieldPointSeen = pdFALSE;
static uint32_t ulTCBLockCountAtYield = 0xFFU;
static uint32_t ulTaskLockCountAtYield = 0xFFU;
static uint32_t ulISRLockCountAtYield = 0xFFU;
static uint32_t ulNestingAtYield = 0xFFU;

/* What the hooks saw at the interrupt enable of the data group critical
 * section, before the yield point at the preemption enable. */
static BaseType_t xInterruptEnableSeen = pdFALSE;
static uint32_t ulTaskLockCountAtEnable = 0xFFU;
static uint32_t ulISRLockCountAtEnable = 0xFFU;
static uint32_t ulNestingAtEnable = 0xFFU;

/* What the hooks saw for a task that its own core marked to yield. */
static BaseType_t xInEntry = pdFALSE;
static uint32_t ulLoopPasses = 0U;
static BaseType_t xLoopBoundHit = pdFALSE;
static BaseType_t xYieldInEntry = pdFALSE;
static uint32_t ulKernelTaskLockCountAtYield = 0xFFU;
static uint32_t ulKernelISRLockCountAtYield = 0xFFU;

/* ============================  Unity Fixtures  ============================ */

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    pxTestTCB = NULL;
    xTaskCore = -1;
    xDataGroupTaskSpinlock.uxLockCount = 0;
    xDataGroupISRSpinlock.uxLockCount = 0;
    pxMarkAtSpinlock = NULL;
    xMarked = pdFALSE;
    xYieldPointSeen = pdFALSE;
    ulTCBLockCountAtYield = 0xFFU;
    ulTaskLockCountAtYield = 0xFFU;
    ulISRLockCountAtYield = 0xFFU;
    ulNestingAtYield = 0xFFU;
    xInterruptEnableSeen = pdFALSE;
    ulTaskLockCountAtEnable = 0xFFU;
    ulISRLockCountAtEnable = 0xFFU;
    ulNestingAtEnable = 0xFFU;
    xInEntry = pdFALSE;
    ulLoopPasses = 0U;
    xLoopBoundHit = pdFALSE;
    xYieldInEntry = pdFALSE;
    ulKernelTaskLockCountAtYield = 0xFFU;
    ulKernelISRLockCountAtYield = 0xFFU;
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

static void prvStart( void )
{
    uint32_t i;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxTestTCB = ( TCB_t * ) xTaskHandles[ 0 ];
    xTaskCore = pxTestTCB->xTaskRunState;
    TEST_ASSERT_TRUE( ( xTaskCore >= 0 ) && ( xTaskCore < configNUMBER_OF_CORES ) );
    vSetCurrentCore( xTaskCore );
}

/* Records the lock and nesting state at the first point where the yield can be
 * taken, then sets the run state back to the core, as when the task runs
 * again. */
static void prvRecordAtYieldPoint( void )
{
    if( ( xYieldPointSeen == pdFALSE ) &&
        ( portGET_CORE_ID() == xTaskCore ) &&
        ( pxTestTCB->xTaskRunState == TEST_TASK_SCHEDULED_TO_YIELD ) )
    {
        xYieldPointSeen = pdTRUE;
        ulTCBLockCountAtYield = pxTestTCB->xTCBSpinlock.uxLockCount;
        ulTaskLockCountAtYield = xDataGroupTaskSpinlock.uxLockCount;
        ulISRLockCountAtYield = xDataGroupISRSpinlock.uxLockCount;
        ulNestingAtYield = xPortCriticalNestingCount[ xTaskCore ];
        pxTestTCB->xTaskRunState = xTaskCore;
    }
}

/* Records the lock and nesting state at the interrupt enable of a marked task,
 * without changing its run state. */
static void prvRecordAtInterruptEnable( void )
{
    if( ( xInterruptEnableSeen == pdFALSE ) &&
        ( portGET_CORE_ID() == xTaskCore ) &&
        ( pxTestTCB->xTaskRunState == TEST_TASK_SCHEDULED_TO_YIELD ) )
    {
        xInterruptEnableSeen = pdTRUE;
        ulTaskLockCountAtEnable = xDataGroupTaskSpinlock.uxLockCount;
        ulISRLockCountAtEnable = xDataGroupISRSpinlock.uxLockCount;
        ulNestingAtEnable = xPortCriticalNestingCount[ xTaskCore ];
    }
}

/* Records at the yield point only after the interrupt enable was seen. */
static void prvRecordAtYieldPointAfterEnable( void )
{
    if( xInterruptEnableSeen != pdFALSE )
    {
        prvRecordAtYieldPoint();
    }
}

/* Marks the task to yield when it takes pxMarkAtSpinlock, as a request from
 * another core that arrives at that moment does. */
static void prvMarkAtSpinlockHook( BaseType_t xCoreID,
                                   portSPINLOCK_TYPE * pxSpinlock )
{
    if( ( xMarked == pdFALSE ) && ( xCoreID == xTaskCore ) && ( pxSpinlock == pxMarkAtSpinlock ) )
    {
        xMarked = pdTRUE;
        pxTestTCB->xTaskRunState = TEST_TASK_SCHEDULED_TO_YIELD;
    }
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief A task that is marked to yield and enters a TCB critical section
 * releases its TCB spinlock and sets the nesting count to 0 before it enables
 * interrupts.
 *
 * vTaskPreemptionDisable( NULL ) declines its fast path for a marked task and
 * enters the TCB critical section.
 */
void test_coverage_tcb_critical_section_marked_task_releases_lock_before_enable( void )
{
    prvStart();

    pxTestTCB->xTaskRunState = TEST_TASK_SCHEDULED_TO_YIELD;
    vGranularLocksSetEnableInterruptsHook( prvRecordAtYieldPoint );

    vTaskPreemptionDisable( NULL );

    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xYieldPointSeen );
    TEST_ASSERT_EQUAL( 0U, ulTCBLockCountAtYield );
    TEST_ASSERT_EQUAL( 0U, ulNestingAtYield );
}

/**
 * @brief A task that is marked to yield while it enters a data group critical
 * section releases the ISR spinlock and sets the nesting count to 0 before it
 * enables interrupts, and releases the task spinlock before it enables
 * preemption, where the yield is taken.
 *
 * Preemption is still disabled at the interrupt enable, so the task spinlock
 * is still held there. The yield point is the interrupt disable of the TCB
 * critical section that the preemption enable enters.
 */
void test_coverage_data_group_critical_marked_task_releases_isr_lock_before_enable( void )
{
    prvStart();

    pxMarkAtSpinlock = &xDataGroupISRSpinlock;
    vGranularLocksSetGetSpinlockHook( prvMarkAtSpinlockHook );
    vGranularLocksSetEnableInterruptsHook( prvRecordAtInterruptEnable );
    vGranularLocksSetDisableInterruptsHook( prvRecordAtYieldPointAfterEnable );

    taskDATA_GROUP_ENTER_CRITICAL( &xDataGroupTaskSpinlock, &xDataGroupISRSpinlock );

    vGranularLocksSetDisableInterruptsHook( NULL );
    vGranularLocksSetEnableInterruptsHook( NULL );
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xMarked );

    /* At the interrupt enable. */
    TEST_ASSERT_EQUAL( pdTRUE, xInterruptEnableSeen );
    TEST_ASSERT_EQUAL( 0U, ulISRLockCountAtEnable );
    TEST_ASSERT_EQUAL( 1U, ulTaskLockCountAtEnable );
    TEST_ASSERT_EQUAL( 0U, ulNestingAtEnable );

    /* At the yield point. */
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPointSeen );
    TEST_ASSERT_EQUAL( 0U, ulTaskLockCountAtYield );
    TEST_ASSERT_EQUAL( 0U, ulISRLockCountAtYield );

    taskDATA_GROUP_EXIT_CRITICAL( &xDataGroupTaskSpinlock, &xDataGroupISRSpinlock );
}

/**
 * @brief A task that is marked to yield while it takes a data group lock
 * releases the data group spinlock before it enables preemption, where the
 * yield is taken.
 *
 * The hook that records the state runs at the interrupt disable of the TCB
 * critical section that the preemption enable enters.
 */
void test_coverage_data_group_lock_marked_task_releases_lock_before_enable( void )
{
    prvStart();

    pxMarkAtSpinlock = &xDataGroupTaskSpinlock;
    vGranularLocksSetGetSpinlockHook( prvMarkAtSpinlockHook );
    vGranularLocksSetDisableInterruptsHook( prvRecordAtYieldPoint );

    taskDATA_GROUP_LOCK( &xDataGroupTaskSpinlock );

    vGranularLocksSetDisableInterruptsHook( NULL );
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xMarked );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldPointSeen );
    TEST_ASSERT_EQUAL( 0U, ulTaskLockCountAtYield );

    ( void ) taskDATA_GROUP_UNLOCK( &xDataGroupTaskSpinlock );
}

/* ==================  Own core mark from an interrupt  ===================== */

/* Leaves the task in the state that prvYieldCore() leaves it in when an
 * interrupt on the core of the task makes a task of a higher priority ready
 * there and does not yield: marked to yield, with the yield pended, and with no
 * core yield pending in the fake port. */
static void prvMarkFromOwnCoreInterrupt( void )
{
    pxTestTCB->xTaskRunState = TEST_TASK_SCHEDULED_TO_YIELD;
    xYieldPendings[ xTaskCore ] = pdTRUE;
}

/* Counts a pass of a loop that the marked task runs, and stops a loop that
 * does not end after TEST_LOOP_BOUND passes. */
static void prvCountLoopPass( void )
{
    if( ( xInEntry != pdFALSE ) &&
        ( portGET_CORE_ID() == xTaskCore ) &&
        ( pxTestTCB->xTaskRunState == TEST_TASK_SCHEDULED_TO_YIELD ) )
    {
        ulLoopPasses++;

        if( ulLoopPasses >= TEST_LOOP_BOUND )
        {
            xLoopBoundHit = pdTRUE;
            pxTestTCB->xTaskRunState = xTaskCore;
        }
    }
}

/* Counts a pass at each take of the data group spinlock, after the first take
 * marked the task. */
static void prvMarkAndCountAtSpinlockHook( BaseType_t xCoreID,
                                           portSPINLOCK_TYPE * pxSpinlock )
{
    if( ( xCoreID == xTaskCore ) && ( pxSpinlock == &xDataGroupTaskSpinlock ) )
    {
        if( xMarked == pdFALSE )
        {
            xMarked = pdTRUE;
            prvMarkFromOwnCoreInterrupt();
        }
        else
        {
            prvCountLoopPass();
        }
    }
}

/* Records the first yield inside the entry and stands for the switch: when the
 * task runs again its run state is its core and the pended yield is done. */
static void prvYieldInEntry( int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( ( xInEntry != pdFALSE ) && ( portGET_CORE_ID() == xTaskCore ) )
    {
        if( xYieldInEntry == pdFALSE )
        {
            xYieldInEntry = pdTRUE;
            ulTCBLockCountAtYield = pxTestTCB->xTCBSpinlock.uxLockCount;
            ulKernelTaskLockCountAtYield = xTaskSpinlock.uxLockCount;
            ulKernelISRLockCountAtYield = xISRSpinlock.uxLockCount;
            ulTaskLockCountAtYield = xDataGroupTaskSpinlock.uxLockCount;
            ulNestingAtYield = xPortCriticalNestingCount[ xTaskCore ];
        }

        pxTestTCB->xTaskRunState = xTaskCore;
        xYieldPendings[ xTaskCore ] = pdFALSE;
    }
}

static void prvStartOwnCoreMark( void )
{
    prvStart();
    vFakePortYield_Stub( prvYieldInEntry );
    vFakePortYieldWithinAPI_Stub( prvYieldInEntry );
    vGranularLocksSetEnableInterruptsHook( prvCountLoopPass );
}

static void prvAssertYieldedInLoop( void )
{
    TEST_ASSERT_FALSE_MESSAGE( xLoopBoundHit, "The run state loop did not end" );
    TEST_ASSERT_EQUAL( pdTRUE, xYieldInEntry );
    TEST_ASSERT_EQUAL( 0U, ulKernelTaskLockCountAtYield );
    TEST_ASSERT_EQUAL( 0U, ulKernelISRLockCountAtYield );
    TEST_ASSERT_EQUAL( 0U, ulNestingAtYield );
    TEST_ASSERT_EQUAL( xTaskCore, pxTestTCB->xTaskRunState );
}

/**
 * @brief A task that its own core marked to yield from an interrupt, with no
 * yield interrupt pending, yields in the TCB critical section loop of
 * vTaskPreemptionDisable( NULL ) with its TCB spinlock released.
 */
void test_coverage_tcb_critical_section_own_core_mark_yields( void )
{
    prvStartOwnCoreMark();
    prvMarkFromOwnCoreInterrupt();

    xInEntry = pdTRUE;
    vTaskPreemptionDisable( NULL );
    xInEntry = pdFALSE;

    vGranularLocksSetEnableInterruptsHook( NULL );

    prvAssertYieldedInLoop();
    TEST_ASSERT_EQUAL( 0U, ulTCBLockCountAtYield );
    TEST_ASSERT_EQUAL( 1U, ulLoopPasses );

    vTaskPreemptionEnable( NULL );
}

/**
 * @brief A task that its own core marked to yield from an interrupt, with no
 * yield interrupt pending, yields in the kernel critical section loop of a
 * kernel function with both kernel spinlocks released.
 */
void test_coverage_kernel_critical_section_own_core_mark_yields( void )
{
    prvStartOwnCoreMark();
    prvMarkFromOwnCoreInterrupt();

    xInEntry = pdTRUE;
    vTaskPrioritySet( NULL, 1 );
    xInEntry = pdFALSE;

    vGranularLocksSetEnableInterruptsHook( NULL );

    prvAssertYieldedInLoop();
    TEST_ASSERT_EQUAL( 1U, ulLoopPasses );
}

/**
 * @brief A task that its own core marked to yield from an interrupt, with no
 * yield interrupt pending, yields in the loop of vTaskSuspendAll() with both
 * kernel spinlocks released, before it suspends the scheduler.
 */
void test_coverage_scheduler_suspension_own_core_mark_yields( void )
{
    prvStartOwnCoreMark();
    prvMarkFromOwnCoreInterrupt();

    xInEntry = pdTRUE;
    vTaskSuspendAll();
    xInEntry = pdFALSE;

    vGranularLocksSetEnableInterruptsHook( NULL );

    prvAssertYieldedInLoop();
    TEST_ASSERT_EQUAL( 1U, ulLoopPasses );

    ( void ) xTaskResumeAll();
}

/**
 * @brief A task that its own core marked to yield from an interrupt while it
 * took a data group lock yields at the preemption enable of the data group
 * lock loop, with the data group spinlock released.
 */
void test_coverage_data_group_lock_own_core_mark_yields( void )
{
    prvStartOwnCoreMark();
    vGranularLocksSetGetSpinlockHook( prvMarkAndCountAtSpinlockHook );

    xInEntry = pdTRUE;
    taskDATA_GROUP_LOCK( &xDataGroupTaskSpinlock );
    xInEntry = pdFALSE;

    vGranularLocksSetGetSpinlockHook( NULL );
    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xMarked );
    prvAssertYieldedInLoop();
    TEST_ASSERT_EQUAL( 0U, ulTaskLockCountAtYield );

    ( void ) taskDATA_GROUP_UNLOCK( &xDataGroupTaskSpinlock );
}

/* =====================  Tick of another core  ============================= */

static BaseType_t xYieldCoreTarget = -1;
static uint32_t ulYieldCoreCalls = 0U;

/* Counts the yield requests sent to the core of the task. */
static void prvCountYieldCore( int xCoreID,
                               int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( xCoreID == xYieldCoreTarget )
    {
        ulYieldCoreCalls++;
    }
}

static void prvTickOnOtherCore( void )
{
    const BaseType_t xTickCore = ( xTaskCore + 1 ) % configNUMBER_OF_CORES;

    xYieldCoreTarget = xTaskCore;
    ulYieldCoreCalls = 0U;
    vFakePortYieldCore_Stub( prvCountYieldCore );

    vSetCurrentCore( xTickCore );
    ( void ) xTaskIncrementTick();
    vSetCurrentCore( xTaskCore );
}

/**
 * @brief The tick of another core sends a yield request to the core of a task
 * that its own core marked to yield from an interrupt, so that the task
 * switches even if it does not enter the kernel again.
 */
void test_coverage_tick_requests_yield_of_own_core_marked_task( void )
{
    prvStart();
    prvMarkFromOwnCoreInterrupt();

    prvTickOnOtherCore();

    TEST_ASSERT_EQUAL( 1U, ulYieldCoreCalls );
}

/**
 * @brief The tick of another core does not send a yield request to the core
 * of a task that its own core marked to yield while the task has preemption
 * disabled. The yield waits for the preemption enable.
 */
void test_coverage_tick_skips_own_core_marked_task_with_preemption_disabled( void )
{
    prvStart();
    pxTestTCB->uxPreemptionDisable = 1U;
    prvMarkFromOwnCoreInterrupt();

    prvTickOnOtherCore();

    TEST_ASSERT_EQUAL( 0U, ulYieldCoreCalls );
    pxTestTCB->uxPreemptionDisable = 0U;
}
