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
/*! @file covg_multiple_priorities_no_timeslice_utest.c */

/* C runtime includes. */
#include <stdlib.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

/* Tasks includes */
#include "FreeRTOS.h"
#include "FreeRTOSConfig.h"
#include "event_groups.h"
#include "queue.h"

/* Test includes. */
#include "unity.h"
#include "unity_memory.h"
#include "CException.h"
#include "../global_vars.h"
#include "../smp_utest_common.h"
#include <assert.h>

/* Mock includes. */
#include "mock_timers.h"
#include "mock_list.h"
#include "mock_list_macros.h"
#include "mock_fake_assert.h"
#include "mock_fake_port.h"
#include "mock_local_portable.h"

/* =================================  MACROS  =============================== */

/**
 * @brief CException code for when a configASSERT should be intercepted.
 */
#define configASSERT_E    0xAA101
#define EXIT_LOOP         0xAA102

/**
 * @brief Expect a configASSERT from the function called.
 *  Break out of the called function when this occurs.
 * @details Use this macro when the call passed in as a parameter is expected
 * to cause invalid memory access.
 */
#define EXPECT_ASSERT_BREAK( call )                 \
    do                                              \
    {                                               \
        shouldAbortOnAssertion = true;              \
        CEXCEPTION_T e = CEXCEPTION_NONE;           \
        Try                                         \
        {                                           \
            call;                                   \
            TEST_FAIL();                            \
        }                                           \
        Catch( e )                                  \
        {                                           \
            TEST_ASSERT_EQUAL( configASSERT_E, e ); \
        }                                           \
    } while( 0 )

/* ============================  GLOBAL VARIABLES =========================== */

/**
 * @brief Global idle task name pointer.
 */
const char * pcIdleTaskName = "IDLE";

/**
 * @brief Global counter for the number of assertions in code.
 */
static int assertionFailed = 1;

/**
 * @brief Flag which denotes if test need to abort on assertion.
 */
static BaseType_t shouldAbortOnAssertion;

/* ===========================  EXTERN VARIABLES  =========================== */

extern volatile UBaseType_t uxDeletedTasksWaitingCleanUp;
extern volatile UBaseType_t xSchedulerRunning;
extern volatile BaseType_t xYieldPendings[ configNUMBER_OF_CORES ];
extern volatile TCB_t * pxCurrentTCBs[ configNUMBER_OF_CORES ];
extern TaskHandle_t xIdleTaskHandles[ configNUMBER_OF_CORES ];
extern volatile BaseType_t xYieldForTask;
extern volatile BaseType_t xYieldRequired;
extern volatile UBaseType_t uxCurrentNumberOfTasks;
extern volatile UBaseType_t uxSchedulerSuspended;
extern volatile UBaseType_t uxTopReadyPriority;
extern List_t pxReadyTasksLists[ configMAX_PRIORITIES ];
extern List_t xDelayedTaskList1;
extern List_t xDelayedTaskList2;
extern List_t xTasksWaitingTermination;
extern List_t xSuspendedTaskList;
extern UBaseType_t uxTaskNumber;
extern volatile TickType_t xTickCount;
extern volatile TickType_t xNextTaskUnblockTime;
extern List_t xSuspendedTaskList;
extern List_t xPendingReadyList;
extern volatile TickType_t xPendedTicks;

/* ===========================  EXTERN FUNCTIONS  =========================== */

extern BaseType_t prvCreateIdleTasks( void );

/* ==========================  STATIC FUNCTIONS  ========================== */

void vApplicationPassiveIdleHook( void )
{
    /* Adding this function to pass compilation. */
}

static void vFakeAssertStub( bool x,
                             char * file,
                             int line,
                             int cmock_num_calls )
{
    if( !x )
    {
        assertionFailed++;

        if( shouldAbortOnAssertion == pdTRUE )
        {
            Throw( configASSERT_E );
        }
    }
}

/* ============================  Unity Fixtures  ============================ */
/*! called before each testcase */
void setUp( void )
{
    /* Reset the idle task name to default value. */
    pcIdleTaskName = "IDLE";

    vFakeAssert_StubWithCallback( vFakeAssertStub );

    UnityMalloc_StartTest();
}

/*! called after each testcase */
void tearDown( void )
{
    UnityMalloc_EndTest();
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


/* ==========================  HELPER FUNCTIONS  ========================== */

void * pvPortMalloc( size_t xSize )
{
    return unity_malloc( xSize );
}

void vPortFree( void * pv )
{
    return unity_free( pv );
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief vTaskSuspend - suspends the running task
 *
 * This test is used to suspend a running task when task is actively
 * running and not scheduled to yield.
 *
 * <b>Coverage</b>
 * @code{c}
 * if( xSchedulerRunning != pdFALSE )
 * {
 *      if( xTaskRunningOnCore == portGET_CORE_ID() )
 *      {
 *          configASSERT( uxSchedulerSuspended == 0 );
 *          vTaskYieldWithinAPI();
 *      }
 *      else
 *      {
 *          prvYieldCore( xTaskRunningOnCore );
 *      }
 * }
 * else
 * {
 *      mtCOVERAGE_TEST_MARKER();
 * }
 * @endcode
 * ( xSchedulerRunning != pdFALSE ) is false.
 */
void test_coverage_vTaskSuspend_scheduler_running_false( void )
{
    TCB_t xTaskTCBs[ 1 ] = { NULL };

    /* Setup the variables and structure. */
    xTaskTCBs[ 0 ].uxPriority = 1;
    xYieldPendings[ 0 ] = pdFALSE;
    pxCurrentTCBs[ 0 ] = &xTaskTCBs[ 0 ];
    pxCurrentTCBs[ 0 ]->xTaskRunState = 1;
    xSchedulerRunning = pdFALSE;

    vFakePortEnterCriticalSection_Expect();
    uxListRemove_ExpectAnyArgsAndReturn( pdTRUE );
    listLIST_ITEM_CONTAINER_ExpectAnyArgsAndReturn( NULL );
    vListInsertEnd_ExpectAnyArgs();
    vFakePortExitCriticalSection_Expect();

    /* API call. */
    vTaskSuspend( &xTaskTCBs[ 0 ] );

    /* Validation. */
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ 0 ] );
    TEST_ASSERT_EQUAL( 1, pxCurrentTCBs[ 0 ]->xTaskRunState );
}

/**
 * @brief vTaskSuspend - suspends the task
 *
 * This test is used to ensure that one of the macro's conditions
 * where TaskRunState is greater than zero is set to false.
 *
 * <b>Coverage</b>
 * @code{c}
 * if( taskTASK_IS_RUNNING( pxTCB ) == pdTRUE )
 * @endcode
 * ( taskTASK_IS_RUNNING( pxTCB ) ) is false.
 */

void test_coverage_vTaskSuspend_running_state_below_range( void )
{
    TCB_t xTaskTCBs[ 1 ] = { NULL };

    /* Setup the variables and structure. */
    xTaskTCBs[ 0 ].uxPriority = 1;
    xYieldPendings[ 0 ] = pdFALSE;
    pxCurrentTCBs[ 0 ] = &xTaskTCBs[ 0 ];
    pxCurrentTCBs[ 0 ]->xTaskRunState = -1;
    xSchedulerRunning = pdFALSE;

    vFakePortEnterCriticalSection_Expect();
    uxListRemove_ExpectAnyArgsAndReturn( pdTRUE );
    listLIST_ITEM_CONTAINER_ExpectAnyArgsAndReturn( NULL );
    vListInsertEnd_ExpectAnyArgs();
    vFakePortExitCriticalSection_Expect();

    /* API call. */
    vTaskSuspend( &xTaskTCBs[ 0 ] );

    /* Validation. */
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ 0 ] );
    TEST_ASSERT_EQUAL( -1, pxCurrentTCBs[ 0 ]->xTaskRunState );
}

/**
 * @brief vTaskSuspend - suspends the task
 *
 * This test is used to cover the case where the other macro condition where
 * TaskRunState is less than configNUMBER_OF_CORES is set to false.
 *
 * <b>Coverage</b>
 * @code{c}
 * if( taskTASK_IS_RUNNING( pxTCB ) == pdTRUE )
 * @endcode
 * ( taskTASK_IS_RUNNING( pxTCB ) ) is false.
 */

void test_coverage_vTaskSuspend_running_state_above_range( void )
{
    TCB_t xTaskTCBs[ 1 ] = { NULL };

    /* Setup the variables and structure. */
    xTaskTCBs[ 0 ].uxPriority = 1;
    xYieldPendings[ 0 ] = pdFALSE;
    pxCurrentTCBs[ 0 ] = &xTaskTCBs[ 0 ];
    pxCurrentTCBs[ 0 ]->xTaskRunState = configNUMBER_OF_CORES + 1;

    vFakePortEnterCriticalSection_Expect();
    uxListRemove_ExpectAnyArgsAndReturn( pdTRUE );
    listLIST_ITEM_CONTAINER_ExpectAnyArgsAndReturn( NULL );
    vListInsertEnd_ExpectAnyArgs();
    vFakePortExitCriticalSection_Expect();

    /* API call. */
    vTaskSuspend( &xTaskTCBs[ 0 ] );

    /* Validation. */
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ 0 ] );
    TEST_ASSERT_EQUAL( configNUMBER_OF_CORES + 1, pxCurrentTCBs[ 0 ]->xTaskRunState );
}

/**
 * @brief vTaskPrioritySet - sets the priority
 *
 * This test is to change the priorities of non
 * running tasks
 *
 * <b>Coverage</b>
 * @code{c}
 * else if( taskTASK_IS_RUNNING( pxTCB ) == pdTRUE )
 * @endcode
 * ( taskTASK_IS_RUNNING( pxTCB ) ) is false.
 */
void test_coverage_vTaskPrioritySet_non_running_state( void )
{
    TCB_t xTaskTCBs[ 1 ] = { NULL };

    /* Setup the variables and structure. */
    xTaskTCBs[ 0 ].uxPriority = 4;
    xTaskTCBs[ 0 ].uxBasePriority = 4;
    xTaskTCBs[ 0 ].xTaskRunState = configNUMBER_OF_CORES + 1;

    vFakeAssert_Ignore();
    vFakePortCheckIfInISR_StopIgnore();
    vFakePortEnterCriticalSection_Ignore();
    vFakePortYieldCore_CMockIgnore();
    listGET_LIST_ITEM_VALUE_ExpectAnyArgsAndReturn( ( TickType_t ) 0x80000000UL );
    listIS_CONTAINED_WITHIN_ExpectAnyArgsAndReturn( pdFALSE );
    vFakePortExitCriticalSection_Ignore();

    /* API call. */
    vTaskPrioritySet( &xTaskTCBs[ 0 ], 2 );

    /* Validation. */
    TEST_ASSERT_EQUAL( configNUMBER_OF_CORES + 1, xTaskTCBs[ 0 ].xTaskRunState );
    TEST_ASSERT_EQUAL( 2, xTaskTCBs[ 0 ].uxPriority );
}

/**
 * @brief vTaskPrioritySet - sets the priority
 *
 * This test verifies that a running task whose preemption is disabled is not
 * preempted when its priority is lowered. Without granular locks no yield is
 * requested for its core.
 *
 * <b>Coverage</b>
 * @code{c}
 * if( pxTCB->uxPreemptionDisable == 0U )
 * @endcode
 * ( pxTCB->uxPreemptionDisable == 0U ) is false.
 */
void test_coverage_vTaskPrioritySet_running_state( void )
{
    TCB_t xTaskTCBs[ 1 ] = { NULL };

    /* Setup the variables and structure. */
    xTaskTCBs[ 0 ].uxPriority = 4;
    xTaskTCBs[ 0 ].uxBasePriority = 4;
    xTaskTCBs[ 0 ].uxPreemptionDisable = 1U;
    xTaskTCBs[ 0 ].xTaskRunState = 1;
    pxCurrentTCBs[ 1 ] = &xTaskTCBs[ 0 ];
    xYieldPendings[ 1 ] = pdFALSE;

    vFakeAssert_Ignore();
    vFakePortCheckIfInISR_StopIgnore();
    vFakePortEnterCriticalSection_Ignore();
    vFakePortYieldCore_CMockIgnore();
    listGET_LIST_ITEM_VALUE_ExpectAnyArgsAndReturn( ( TickType_t ) 0x80000000UL );
    listIS_CONTAINED_WITHIN_ExpectAnyArgsAndReturn( pdFALSE );
    vFakePortExitCriticalSection_Ignore();

    /* API call. */
    vTaskPrioritySet( &xTaskTCBs[ 0 ], 2 );

    /* Validation. */
    TEST_ASSERT_EQUAL( 2, xTaskTCBs[ 0 ].uxPriority );
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ 1 ] );
    TEST_ASSERT_EQUAL( 1, xTaskTCBs[ 0 ].xTaskRunState ); /* Not asked to yield. */
}

/**
 * @brief prvYieldCore - xCoreID is not equal to current core id.
 *
 * This test ensures that the  first condition is true while the second
 * condition is false in the if statement, so we will be performing the
 * action with portYIELD_CORE, and the task is put in the yielding state
 *
 * <b>Coverage</b>
 * @code{c}
 * if( ( portCHECK_IF_IN_ISR() == pdTRUE ) && ( xCoreID == portGET_CORE_ID() ) )
 * ...
 * @endcode
 * ( portCHECK_IF_IN_ISR() == pdTRUE ) is true.
 * ( xCoreID == portGET_CORE_ID() ) is false.
 */
void test_coverage_prvYieldCore_core_id_ne_current_coreid( void )
{
    TCB_t task;
    TCB_t task2;
    TaskHandle_t xTaskHandle;

    task.xTaskRunState = 1;   /* running on core 1 */
    task2.xTaskRunState = -2; /* running on core 2 taskTASK_YIELDING  */
    task.uxPreemptionDisable = 1U;
    task2.uxPreemptionDisable = 0U;
    xTaskHandle = &task;
    pxCurrentTCBs[ 0 ] = &task;
    pxCurrentTCBs[ 1 ] = &task;
    pxCurrentTCBs[ 2 ] = &task2;
    xSchedulerRunning = pdTRUE;

    /* A yield was pended for core 1 while preemption of task was disabled. */
    xYieldPendings[ 1 ] = pdTRUE;

    /* Test Expectations */
    vFakePortEnterCriticalSection_Expect();
    vFakePortExitCriticalSection_Expect();
    vFakePortEnterCriticalSection_Expect();
    /* Entering prvYieldCore */
    vFakePortGetCoreID_ExpectAndReturn( 2 );
    vFakePortYieldCore_Expect( 1 );
    /* Leaving prvYieldCore */
    vFakePortExitCriticalSection_Expect();

    /* API call */
    vTaskPreemptionEnable( xTaskHandle );

    /* Test Assertions */
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ 2 ] );
    TEST_ASSERT_EQUAL( -2, pxCurrentTCBs[ 1 ]->xTaskRunState ); /* yielding state */
    TEST_ASSERT_EQUAL( -2, task.xTaskRunState );                /* yielding state */
}

/**
 * @brief prvYieldCore - task runstate equal to yielding.
 *
 * This test ensures that when the task is already in the yielding state,
 *        nothing is done
 *
 * <b>Coverage</b>
 * @code{c}
 * if( pxCurrentTCBs[ xCoreID ]->xTaskRunState != taskTASK_YIELDING )
 * @endcode
 * ( pxCurrentTCBs[ xCoreID ]->xTaskRunState != taskTASK_YIELDING ) is false.
 */
void test_coverage_prvYieldCore_runstate_eq_yielding( void )
{
    TCB_t task;
    TCB_t task2;
    TaskHandle_t xTaskHandle;

    task.xTaskRunState = 1;   /* running on core 1 */
    task2.xTaskRunState = -2; /* running on core 2 taskTASK_YIELDING  */
    task.uxPreemptionDisable = 1U;
    task2.uxPreemptionDisable = 0U;
    xTaskHandle = &task;
    pxCurrentTCBs[ 0 ] = &task;
    pxCurrentTCBs[ 1 ] = &task2;
    pxCurrentTCBs[ 2 ] = &task2;
    xSchedulerRunning = pdTRUE;

    /* A yield was pended for core 1 while preemption of task was disabled. */
    xYieldPendings[ 1 ] = pdTRUE;

    /* Test Expectations */
    vFakePortEnterCriticalSection_Expect();
    vFakePortExitCriticalSection_Expect();
    vFakePortEnterCriticalSection_Expect();
    /* Entering prvYieldCore */
    vFakePortGetCoreID_ExpectAndReturn( 2 );
    /* Leaving prvYieldCore */
    vFakePortExitCriticalSection_Expect();

    /* API call */
    vTaskPreemptionEnable( xTaskHandle );

    /* Test Assertions */
    TEST_ASSERT_EQUAL( pdFALSE, xYieldPendings[ 2 ] );
    TEST_ASSERT_EQUAL( -2, pxCurrentTCBs[ 1 ]->xTaskRunState ); /* yielding */
    TEST_ASSERT_EQUAL( 1, task.xTaskRunState );                 /* nothing has changed */
}

/**
 * @brief This test ensures that when we call eTaskGetState with a task that is
 *        not running eReady is returned
 *
 * <b>Coverage</b>
 * @code{c}
 * eTaskGetSate( xTask );
 *
 * if( taskTASK_IS_RUNNING( pxTCB ) == pdTRUE )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * INCLUDE_eTaskGetState = 1
 * configUSE_TRACE_FACILITY = 1
 * INCLUDE_xTaskAbortDelay = 1
 */
void test_coverage_eTaskGetState_task_not_running( void )
{
    TCB_t task = { 0 };
    TaskHandle_t xTask = &task;

    task.xTaskRunState = configNUMBER_OF_CORES + 2;
    List_t list = { 0 };
    eTaskState xRet;

    /* Test Expectations */
    vFakePortEnterCriticalSection_Expect();
    listLIST_ITEM_CONTAINER_ExpectAnyArgsAndReturn( &list );
    listLIST_ITEM_CONTAINER_ExpectAnyArgsAndReturn( NULL ); /* Event list container is NULL. */
    vFakePortExitCriticalSection_Expect();

    /* API Call */
    xRet = eTaskGetState( xTask );

    /* Test Verifications */
    TEST_ASSERT_EQUAL( eReady, xRet );
}

/**
 * @brief This test ensures that when we call vTaskPreemtionDisable with a null
 *        handle, the pxCurrentTCBs of the running core is used
 *
 * <b>Coverage</b>
 * @code{c}
 * vTaskPreemptionEnable( xTask );
 *
 * pxTCB = prvGetTCBFromHandle( xTask );
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * INCLUDE_eTaskGetState = 1
 * configUSE_TRACE_FACILITY = 1
 * INCLUDE_xTaskAbortDelay = 1
 * INCLUDE_xTaskGetCurrentTaskHandle = 1
 * configUSE_MUTEXES = 1
 */
void test_coverage_vTaskPreemptionDisable_null_handle( void )
{
    TCB_t xTask = { 0 };

    pxCurrentTCBs[ 0 ] = &xTask;

    /* Test Expectations */
    vFakePortEnterCriticalSection_Expect();
    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );
    vFakePortExitCriticalSection_Expect();

    /* API Call */
    vTaskPreemptionDisable( NULL );

    /* Test Verifications */
    TEST_ASSERT_EQUAL( pdTRUE, pxCurrentTCBs[ 0 ]->uxPreemptionDisable );
}

/**
 * @brief This test ensures that when we call prvGetExpectedIdleTime and the top
 *        ready priority is greater than the idle task, we return zero,
 *        as a suggestion to sleep
 *
 * <b>Coverage</b>
 * @code{c}
 * prvGetExpectedIdleTime();
 *
 * if( uxTopReadyPriority > tskIDLE_PRIORITY )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * configUSE_TICKLESS_IDLE != 0
 * configUSE_PORT_OPTIMISED_TASK_SELECTION = 0
 */
void test_coverage_prvGetExpectedIdleTime_top_priority_gt_idle_prio( void )
{
    CEXCEPTION_T e = CEXCEPTION_NONE;
    TCB_t xTCB = { 0 };

    pxCurrentTCBs[ 0 ] = &xTCB;

    xTCB.uxPriority = tskIDLE_PRIORITY + 1;

    /* Test Setup */
    uxDeletedTasksWaitingCleanUp = 0;
    uxTopReadyPriority = tskIDLE_PRIORITY;

    /* Test Expectations */
    vFakePortYield_Expect();


    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( configNUMBER_OF_CORES - 1 );


    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );


    listCURRENT_LIST_LENGTH_ExpectAndThrow( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ),
                                            EXIT_LOOP );


    /* API Call */
    portTASK_FUNCTION( prvIdleTask, args );

    Try
    {
        prvIdleTask( NULL );
    }
    Catch( e )
    {
        if( e == EXIT_LOOP )
        {
            TEST_PASS();
        }
        else
        {
            TEST_FAIL();
        }
    }
    /* Test Verifications */

    /* this function (vPortSuppressTicksAndSleep_Expect) not being called is the aim of this test, it proves that the
     * task  did not go to sleep, technically nothing happens */
}

/**
 * @brief This test ensures that when we call prvGetExpectedIdleTime, and the
 *        ready tasks lists contains more than one element,
 *        then we return zero as a suggestion to sleep
 *
 * <b>Coverage</b>
 * @code{c}
 * prvGetExpectedIdleTime();
 *
 * else if( listCURRENT_LIST_LENGTH( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ) ) > 1 )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * configUSE_TICKLESS_IDLE != 0
 * configUSE_PORT_OPTIMISED_TASK_SELECTION = 0
 */
void test_coverage_prvGetExpectedIdleTime_ready_list_gt_one( void )
{
    CEXCEPTION_T e = CEXCEPTION_NONE;
    TCB_t xTCB = { 0 };

    pxCurrentTCBs[ 0 ] = &xTCB;
    xTCB.uxPriority = tskIDLE_PRIORITY;

    /* Test Setup */
    uxDeletedTasksWaitingCleanUp = 0;
    uxTopReadyPriority = tskIDLE_PRIORITY;

    /* Test Expectations */
    vFakePortYield_Expect();

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( configNUMBER_OF_CORES - 1 );

    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( configNUMBER_OF_CORES - 1 );

    listCURRENT_LIST_LENGTH_ExpectAndThrow( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ),
                                            EXIT_LOOP );

    /* API Call */
    portTASK_FUNCTION( prvIdleTask, args );

    Try
    {
        prvIdleTask( NULL );
    }
    Catch( e )
    {
        if( e == EXIT_LOOP )
        {
            TEST_PASS();
        }
        else
        {
            TEST_FAIL();
        }
    }
    /* Test Verifications */

    /* this function (vPortSuppressTicksAndSleep_Expect) not being called is the aim of this test, it proves that the
     * task  did not go to sleep, technically nothing happens */
}

/**
 * @brief This test ensures that when we call prvIdleTask and the ready tasks
 *        lists contains 1 elemets and  the top ready priority is less or equal
 *        to the idle priority, then we let the suggested time to sleep is
 *        returned
 *
 * <b>Coverage</b>
 * @code{c}
 * prvGetExpectedIdleTime();
 *
 * else if( listCURRENT_LIST_LENGTH( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ) ) > 1 )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * configUSE_TICKLESS_IDLE != 0
 * configUSE_PORT_OPTIMISED_TASK_SELECTION = 0
 */
void test_coverage_prvGetExpectedIdleTime_ready_list_eq_1( void )
{
    CEXCEPTION_T e = CEXCEPTION_NONE;
    TCB_t xTCB = { 0 };

    xTickCount = 230;
    xNextTaskUnblockTime = 240; /* expectedidletime = xNextTaskUnblockTime - xTickCount */
    pxCurrentTCBs[ 0 ] = &xTCB;
    xTCB.uxPriority = tskIDLE_PRIORITY;

    /* Test Setup */
    uxDeletedTasksWaitingCleanUp = 0;
    uxTopReadyPriority = tskIDLE_PRIORITY;

    /* Test Expectations */
    vFakePortYield_Expect();
    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 1 );

    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 1 );

    /* vTaskSuspendAll */
    vFakePortAssertIfISR_Expect();
    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortGetTaskLock_Expect( 0 );
    /* prvCheckForRunStateChange */
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortAssertIfISR_Expect();
    /* End of prvCheckForRunStateChange */
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortGetISRLock_Expect( 0 );
    vFakePortReleaseISRLock_Expect( 0 );
    vFakePortClearInterruptMask_Expect( 0 );
    /* End of vTaskSuspendAll */

    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 1 );

    /* Test Verifications */

    /* this function being called is the aim of this test, it proves that the
     * task went to sleep the specified amount of time. */
    vPortSuppressTicksAndSleep_Expect( xNextTaskUnblockTime - xTickCount );

    vFakePortEnterCriticalSection_Expect();
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortReleaseTaskLock_Expect( 0 );
    vFakePortExitCriticalSection_Expect();

    listCURRENT_LIST_LENGTH_ExpectAndThrow( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ),
                                            EXIT_LOOP );


    /* API Call */
    portTASK_FUNCTION( prvIdleTask, args );

    Try
    {
        prvIdleTask( NULL );
    }
    Catch( e )
    {
        if( e == EXIT_LOOP )
        {
            TEST_PASS();
        }
        else
        {
            TEST_FAIL();
        }
    }
    /* Test Verifications */
    /* the verification of the test is above in the expectations */
}

void port_assert_if_isr_cb( int num_callbacks )
{
    xTickCount = 239;
}

/**
 * @brief This test ensures that when we call prvIdleTask and the ready tasks
 *        lists contains 1 elemets and  the top ready priority is less or equal
 *        to the idle priority, then we let the suggested time to sleep is
 *        returned
 *
 * <b>Coverage</b>
 * @code{c}
 * prvGetExpectedIdleTime();
 *
 * else if( listCURRENT_LIST_LENGTH( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ) ) > 1 )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * configUSE_TICKLESS_IDLE != 0
 * configUSE_PORT_OPTIMISED_TASK_SELECTION = 0
 */
void test_coverage_prvGetExpectedIdleTime_ready_list_eq_2( void )
{
    CEXCEPTION_T e = CEXCEPTION_NONE;
    TCB_t xTCB = { 0 };

    xTickCount = 238;
    xNextTaskUnblockTime = 240; /* expectedidletime = xNextTaskUnblockTime - xTickCount */
    pxCurrentTCBs[ 0 ] = &xTCB;
    xTCB.uxPriority = tskIDLE_PRIORITY;

    /* Test Setup */
    uxDeletedTasksWaitingCleanUp = 0;
    uxTopReadyPriority = tskIDLE_PRIORITY;

    /* Test Expectations */
    vFakePortYield_Expect();
    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( configNUMBER_OF_CORES + 1 );
    vFakePortYield_Expect();

    /* pxCurrentTCB */
    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 0 );

    /* vTaskSuspendAll */
    vFakePortAssertIfISR_Stub( port_assert_if_isr_cb );
    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortGetTaskLock_Expect( 0 );
    /* prvCheckForRunStateChange */
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    /* End of prvCheckForRunStateChange */
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortGetISRLock_Expect( 0 );
    vFakePortReleaseISRLock_Expect( 0 );
    vFakePortClearInterruptMask_Expect( 0 );
    /* End of vTaskSuspendAll */


    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 0 );

    vFakePortEnterCriticalSection_Expect();
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortReleaseTaskLock_Expect( 0 );
    vFakePortExitCriticalSection_Expect();

    listCURRENT_LIST_LENGTH_ExpectAndThrow( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ),
                                            EXIT_LOOP );

    /* API Call */
    portTASK_FUNCTION( prvIdleTask, args );

    Try
    {
        prvIdleTask( NULL );
    }
    Catch( e )
    {
        if( e == EXIT_LOOP )
        {
            TEST_PASS();
        }
        else
        {
            TEST_FAIL();
        }
    }
    /* Test Verifications */

    /* this function (vPortSuppressTicksAndSleep_Expect) not being called is
     * the aim of this test, it proves that the
     * task  did not go to sleep, technically nothing happens */
}

/**
 * @brief This test ensures that when we call prvGetExpectedIdleTime and the top
 *        ready priority is equal than the idle priority,  and the current task
 *        priority is less than or equal the idle priority nothing happens a
 *        zero is returned
 *
 * <b>Coverage</b>
 * @code{c}
 * prvGetExpectedIdleTime();
 *
 * if( uxTopReadyPriority > tskIDLE_PRIORITY )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * configUSE_TICKLESS_IDLE != 0
 * configUSE_PORT_OPTIMISED_TASK_SELECTION = 0
 */
void test_coverage_prvGetExpectedIdleTime_top_ready_prio_gt_idle_prio_current_prio_lt_idle( void )
{
    CEXCEPTION_T e = CEXCEPTION_NONE;
    TCB_t xTCB = { 0 };

    pxCurrentTCBs[ 0 ] = &xTCB;

    /* Test Setup */
    uxDeletedTasksWaitingCleanUp = 0;
    xTCB.uxPriority = tskIDLE_PRIORITY;
    uxTopReadyPriority = tskIDLE_PRIORITY + 1;

    /* Test Expectations */
    vFakePortYield_Expect();

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 0 );

    ulFakePortSetInterruptMask_ExpectAndReturn( 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    vFakePortClearInterruptMask_Expect( 0 );

    listCURRENT_LIST_LENGTH_ExpectAnyArgsAndReturn( 1 );
    listCURRENT_LIST_LENGTH_ExpectAndThrow( &( pxReadyTasksLists[ tskIDLE_PRIORITY ] ),
                                            EXIT_LOOP );


    /* API Call */
    portTASK_FUNCTION( prvIdleTask, args );

    Try
    {
        prvIdleTask( NULL );
    }
    Catch( e )
    {
        if( e == EXIT_LOOP )
        {
            TEST_PASS();
        }
        else
        {
            TEST_FAIL();
        }
    }
    /* Test Verifications */

    /* this function (vPortSuppressTicksAndSleep_Expect) not being called is
     * the aim of this test, it proves that the
     * task  did not go to sleep, technically nothing happens */
}

/**
 * @brief This test ensures that when we call prvCreateIdleTasks with and idle
 *        name that is just as long as configMAX_TASK_NAME_LEN
 *        no core id number is added at the end
 *
 * <b>Coverage</b>
 * @code{c}
 * prvCreateIdleTasks();
 *
 * if( x < configMAX_TASK_NAME_LEN )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 */
void test_coverage_prvCreateIdleTasks_name_within_max_len( void )
{
    BaseType_t prvCreateIdleTasks( void );

    TCB_t * xIdleTask;
    TCB_t xTask = { 0 };
    int i;
    UBaseType_t uxPriority;

    pcIdleTaskName = "IDLE longXX";
    xSchedulerRunning = pdFALSE;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        pxCurrentTCBs[ i ] = &xTask;
    }

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        /* prvInitialiseNewTask */
        vListInitialiseItem_ExpectAnyArgs();
        vListInitialiseItem_ExpectAnyArgs();
        listSET_LIST_ITEM_VALUE_ExpectAnyArgs();
        pxPortInitialiseStack_ExpectAnyArgsAndReturn( NULL );

        /* prvAddNewTaskToReadyList. */
        vFakePortEnterCriticalSection_Expect();

        /* prvInitialiseTaskLists call when first task is initialised. */
        if( i == 0 )
        {
            for( uxPriority = ( UBaseType_t ) 0U; uxPriority < ( UBaseType_t ) configMAX_PRIORITIES; uxPriority++ )
            {
                vListInitialise_Expect( &pxReadyTasksLists[ uxPriority ] );
            }

            vListInitialise_Expect( &xDelayedTaskList1 );
            vListInitialise_Expect( &xDelayedTaskList2 );
            vListInitialise_Expect( &xPendingReadyList );

            vListInitialise_Expect( &xTasksWaitingTermination );
            vListInitialise_Expect( &xSuspendedTaskList );
        }

        listINSERT_END_ExpectAnyArgs();
        portSetupTCB_CB_ExpectAnyArgs();
        vFakePortExitCriticalSection_Expect();
    }

    /* API Call */
    prvCreateIdleTasks();

    /* Test Verifications */
    xIdleTask = ( TCB_t * ) xIdleTaskHandles[ 0 ];
    TEST_ASSERT_EQUAL_STRING( "IDLE longX0", xIdleTask->pcTaskName );

    /* Clean up idle task. */
    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        vPortFreeStack( xIdleTaskHandles[ i ]->pxStack );
        vPortFree( xIdleTaskHandles[ i ] );
        xIdleTaskHandles[ i ] = NULL;
    }
}

/**
 * @brief This test ensures that when we call prvCreateIdleTasks with and idle
 *        name that is longer than  configMAX_TASK_NAME_LEN the name is
 *        truncated to configMAX_TASK_NAME_LEN
 *
 * <b>Coverage</b>
 * @code{c}
 * prvCreateIdleTasks();
 *
 * if( x < configMAX_TASK_NAME_LEN )
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 */
void test_coverage_prvCreateIdleTasks_name_too_long( void )
{
    BaseType_t prvCreateIdleTasks( void );

    TCB_t xTask = { 0 };
    TCB_t * xIdleTask;
    int i;

    pcIdleTaskName = "IDLE long name";

    uxCurrentNumberOfTasks = 2;
    xSchedulerRunning = pdFALSE;

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        pxCurrentTCBs[ i ] = &xTask;
    }

    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        /* prvInitialiseNewTask */
        vListInitialiseItem_ExpectAnyArgs();
        vListInitialiseItem_ExpectAnyArgs();
        listSET_LIST_ITEM_VALUE_ExpectAnyArgs();
        pxPortInitialiseStack_ExpectAnyArgsAndReturn( NULL );

        vFakePortEnterCriticalSection_Expect();
        listINSERT_END_ExpectAnyArgs();
        portSetupTCB_CB_ExpectAnyArgs();
        vFakePortExitCriticalSection_Expect();
    }

    prvCreateIdleTasks();

    xIdleTask = ( TCB_t * ) xIdleTaskHandles[ 0 ];

    /* Test Verifications */
    TEST_ASSERT_EQUAL_STRING_LEN( "IDLE long 0",
                                  xIdleTask->pcTaskName,
                                  configMAX_TASK_NAME_LEN - 1 );

    /* Clean up idle task. */
    for( i = 0; i < configNUMBER_OF_CORES; i++ )
    {
        vPortFreeStack( xIdleTaskHandles[ i ]->pxStack );
        vPortFree( xIdleTaskHandles[ i ] );
        xIdleTaskHandles[ i ] = NULL;
    }
}


/**
 * @brief This test ensures that if the scheduler is not running, and the
 *        scheduler is suspended, taskSCHEDULER_SUSPENDED is returned
 *
 * <b>Coverage</b>
 * @code{c}
 * xTaskGetSchedulerState();
 *
 * taskENTER_CRITICAL();
 * taskEXIT_CRITICAL();
 *
 * @endcode
 *
 * configNUMBER_OF_CORES > 1
 * INCLUDE_xTaskGetSchedulerState = 1
 * configUSE_TIMERS = 1
 */
void test_coverage_xTaskGetSchedulerState_scheduler_not_running_and_suspended( void )
{
    BaseType_t xRet;

    xSchedulerRunning = pdTRUE;
    uxSchedulerSuspended = pdTRUE;

    vFakePortEnterCriticalSection_Expect();
    vFakePortExitCriticalSection_Expect();

    xRet = xTaskGetSchedulerState();

    TEST_ASSERT_EQUAL( taskSCHEDULER_SUSPENDED, xRet );
}

/**
 * @brief eTaskConfirmSleepModeStatus - confirm no task is waiting for timeout.
 *
 * All the tasks except idle tasks are in suspended list. The system can stay in
 * a low power state. This is a regression test for SMP to ensure uxNonApplicationTasks
 * is set to configNUMBER_OF_CORES in the implementation.
 *
 * <b>Coverage</b>
 * @code{c}
 * #if ( INCLUDE_vTaskSuspend == 1 )
 *     else if( listCURRENT_LIST_LENGTH( &xSuspendedTaskList ) == ( uxCurrentNumberOfTasks - uxNonApplicationTasks ) )
 *     {
 *         ...
 *         eReturn = eNoTasksWaitingTimeout;
 *     }
 * #endif
 * @endcode
 * ( listCURRENT_LIST_LENGTH( &xSuspendedTaskList ) == ( uxCurrentNumberOfTasks - uxNonApplicationTasks ) ) is true.
 */
void test_coverage_eTaskConfirmSleepModeStatus_no_tasks_waiting_timeout( void )
{
    eSleepModeStatus eRetStatus;
    UBaseType_t uxSuspendedTask;

    /* Setup */
    xPendedTicks = 0;
    uxSuspendedTask = 3U; /* Assume system has 3 suspended task. */
    xYieldPendings[ 0 ] = 0;

    /* System has uxSuspendedTask number of suspended task and configNUMBER_OF_CORES
     * idle tasks. */
    uxCurrentNumberOfTasks = uxSuspendedTask + configNUMBER_OF_CORES;

    /* Expectations */
    listCURRENT_LIST_LENGTH_ExpectAndReturn( &xPendingReadyList, 0 );
    vFakePortGetCoreID_ExpectAndReturn( 0 );
    listCURRENT_LIST_LENGTH_ExpectAndReturn( &xSuspendedTaskList, uxSuspendedTask );

    /* API Call */
    eRetStatus = eTaskConfirmSleepModeStatus();

    /* Validations */

    /* If the implementation sets uxNonApplicationTasks to a fixed number 1 instead of
     * configNUMBER_OF_CORES, the following assertion will be violated. */
    TEST_ASSERT_EQUAL( eNoTasksWaitingTimeout, eRetStatus );
}
