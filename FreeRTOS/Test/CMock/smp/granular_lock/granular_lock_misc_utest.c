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
extern portSPINLOCK_TYPE xTaskSpinlock;
extern portSPINLOCK_TYPE xISRSpinlock;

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

/* The failed assertions of a case that counts them, and the file and line of
 * the first TEST_MAX_ASSERT_LINES of them. */
#define TEST_MAX_ASSERT_LINES    8U
static uint32_t ulAssertFailures = 0U;
static const char * pcAssertFiles[ TEST_MAX_ASSERT_LINES ];
static int lAssertLines[ TEST_MAX_ASSERT_LINES ];

/* The takes of the kernel task spinlock that the spinlock hook counted. */
static uint32_t ulKernelTaskLockTakes = 0U;

/* The takes of the kernel ISR spinlock, the interrupt enables, the yields and
 * the FromISR interrupt mask calls that the sleep mode case counted. */
static uint32_t ulKernelISRLockTakes = 0U;
static uint32_t ulInterruptEnables = 0U;
static uint32_t ulYields = 0U;
static uint32_t ulMaskSets = 0U;
static uint32_t ulMaskClears = 0U;
static UBaseType_t uxLastMaskCleared = 0U;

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

    /* The give lowers the held count in the queue critical section first. */
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskDecrementMutexHeldCount( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityDisinherit( xTaskHandles[ 1 ] ) );

    TEST_ASSERT_EQUAL( 1U, pxHolder->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxBasePriority );
    TEST_ASSERT_EQUAL( 0U, pxHolder->uxMutexesHeld );
    TEST_ASSERT_EQUAL( &( pxReadyTasksLists[ 1 ] ), listLIST_ITEM_CONTAINER( &( pxHolder->xStateListItem ) ) );
}

static void prvCountAssertFailures( bool x,
                                    char * file,
                                    int line,
                                    int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( x == false )
    {
        if( ulAssertFailures < TEST_MAX_ASSERT_LINES )
        {
            pcAssertFiles[ ulAssertFailures ] = file;
            lAssertLines[ ulAssertFailures ] = line;
        }

        ulAssertFailures++;
    }
}

/* Returns pdTRUE if one of the recorded failed assertions is in tasks.c on a
 * line that holds pcText. */
static BaseType_t prvTasksAssertOn( const char * pcText )
{
    uint32_t i;

    for( i = 0; ( i < ulAssertFailures ) && ( i < TEST_MAX_ASSERT_LINES ); i++ )
    {
        if( ( strstr( pcAssertFiles[ i ], "tasks.c" ) != NULL ) &&
            ( xGranularLocksSourceLineHolds( pcAssertFiles[ i ], lAssertLines[ i ], pcText ) == pdTRUE ) )
        {
            return pdTRUE;
        }
    }

    return pdFALSE;
}

/**
 * @brief A mutex holder that another core suspends while it runs in a port
 * critical section, and that then gives a mutex whose waiter raised its
 * priority, stays suspended.
 *
 * Task W of priority 1 holds a mutex. Task R of priority 3 blocks on it on
 * another core, so W inherits priority 3. W enters a critical section of a
 * port spinlock, as portENTER_CRITICAL() of an application lock does on
 * ESP-IDF. It masks interrupts and raises the nesting count, but holds no
 * kernel lock and leaves preemption enabled, so another core can suspend W
 * while the yield of the core of W waits. W then gives the mutex inside the
 * section and leaves it.
 *
 * Passing means W stays in the suspended list at its base priority and does
 * not run after its core yields, R is woken, and the mutex has no holder.
 */
void test_granular_locks_suspended_running_holder_gives_inherited_mutex( void )
{
    portSPINLOCK_TYPE xApplicationLock = portINIT_SPINLOCK_STATIC;
    SemaphoreHandle_t xMutex;
    Queue_t * pxQueue;
    TCB_t * pxW;
    TCB_t * pxR;
    BaseType_t xCoreW;
    BaseType_t xCoreR;
    BaseType_t xCoreS;
    TCB_t * pxRunningAfterSuspend;
    List_t * pxListAfterSuspend;
    BaseType_t xGiveResult;
    List_t * pxListAfterGive;
    UBaseType_t uxPriorityAfterGive;
    List_t * pxWaiterListAfterGive;
    eTaskState eState;
    uint32_t i;

    ulAssertFailures = 0U;
    vFakeAssert_StubWithCallback( prvCountAssertFailures );

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    pxQueue = ( Queue_t * ) xMutex;

    /* W of priority 1, R of priority 3, and a task of priority 1 for each
     * other core. */
    xTaskCreate( vSmpTestTask, "W", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );
    xTaskCreate( vSmpTestTask, "R", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ 1 ] );

    for( i = 2; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxW = ( TCB_t * ) xTaskHandles[ 0 ];
    pxR = ( TCB_t * ) xTaskHandles[ 1 ];
    xCoreW = pxW->xTaskRunState;
    xCoreR = pxR->xTaskRunState;
    xCoreS = ( ( TCB_t * ) xTaskHandles[ 2 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCoreW >= 0 ) && ( xCoreR >= 0 ) && ( xCoreS >= 0 ) );

    /* W takes the mutex. */
    vSetCurrentCore( xCoreW );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutex, 0 ) );

    /* R blocks on the mutex as xQueueSemaphoreTake() does, which raises the
     * priority of W. */
    vSetCurrentCore( xCoreR );
    taskDATA_GROUP_LOCK( &( pxQueue->xTaskSpinlock ) );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( pxQueue->u.xSemaphore.xMutexHolder ) );
    vTaskPlaceOnEventList( &( pxQueue->xTasksWaitingToReceive ), portMAX_DELAY );
    ( void ) taskDATA_GROUP_UNLOCK( &( pxQueue->xTaskSpinlock ) );
    portYIELD_WITHIN_API();
    TEST_ASSERT_EQUAL_PTR( &( pxQueue->xTasksWaitingToReceive ), listLIST_ITEM_CONTAINER( &( pxR->xEventListItem ) ) );
    TEST_ASSERT_EQUAL( 3U, pxW->uxPriority );

    /* W enters the critical section of the port spinlock. The state inside
     * the section is recorded and checked after W leaves it, so that a failed
     * check does not leave the section entered for the next case. */
    vSetCurrentCore( xCoreW );
    portDISABLE_INTERRUPTS();
    portGET_SPINLOCK( xCoreW, &xApplicationLock );
    portINCREMENT_CRITICAL_NESTING_COUNT( xCoreW );

    /* A third core suspends W while W runs. */
    vSetCurrentCore( xCoreS );
    vTaskSuspend( xTaskHandles[ 0 ] );
    pxRunningAfterSuspend = ( TCB_t * ) pxCurrentTCBs[ xCoreW ];
    pxListAfterSuspend = listLIST_ITEM_CONTAINER( &( pxW->xStateListItem ) );

    /* W gives the mutex inside the section. */
    vSetCurrentCore( xCoreW );
    xGiveResult = xSemaphoreGive( xMutex );
    pxListAfterGive = listLIST_ITEM_CONTAINER( &( pxW->xStateListItem ) );
    uxPriorityAfterGive = pxW->uxPriority;
    pxWaiterListAfterGive = listLIST_ITEM_CONTAINER( &( pxR->xEventListItem ) );

    /* W leaves the section, and its core takes the yield. */
    portDECREMENT_CRITICAL_NESTING_COUNT( xCoreW );
    portRELEASE_SPINLOCK( xCoreW, &xApplicationLock );
    portENABLE_INTERRUPTS();

    TEST_ASSERT_EQUAL_PTR( pxW, pxRunningAfterSuspend );
    TEST_ASSERT_EQUAL_PTR( &xSuspendedTaskList, pxListAfterSuspend );
    TEST_ASSERT_EQUAL( pdPASS, xGiveResult );
    TEST_ASSERT_EQUAL_PTR( &xSuspendedTaskList, pxListAfterGive );
    TEST_ASSERT_EQUAL( 1U, uxPriorityAfterGive );
    TEST_ASSERT_NULL( pxWaiterListAfterGive );

    TEST_ASSERT_EQUAL_PTR( &xSuspendedTaskList, listLIST_ITEM_CONTAINER( &( pxW->xStateListItem ) ) );
    TEST_ASSERT_EQUAL( 1U, pxW->uxPriority );
    TEST_ASSERT_EQUAL( taskTASK_NOT_RUNNING, pxW->xTaskRunState );
    TEST_ASSERT_EQUAL( eSuspended, eTaskGetState( xTaskHandles[ 0 ] ) );
    eState = eTaskGetState( xTaskHandles[ 1 ] );
    TEST_ASSERT_TRUE( ( eState == eRunning ) || ( eState == eReady ) );
    TEST_ASSERT_NULL( xSemaphoreGetMutexHolder( xMutex ) );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );
}

static void prvCountKernelTaskLockTakes( BaseType_t xCoreID,
                                         portSPINLOCK_TYPE * pxSpinlock )
{
    ( void ) xCoreID;

    if( pxSpinlock == &xTaskSpinlock )
    {
        ulKernelTaskLockTakes++;
    }
}

/**
 * @brief A mutex holder that inherited a priority restores its base priority
 * with the kernel lock held.
 *
 * The give takes the kernel task spinlock, moves the holder to the ready list
 * of its base priority, and reports a yield.
 */
void test_granular_locks_priority_disinherit_inherited_takes_kernel_lock( void )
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

    vSetCurrentCore( xHigherCore );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( xTaskHandles[ 1 ] ) );
    TEST_ASSERT_EQUAL( 2U, pxHolder->uxPriority );
    TEST_ASSERT_EQUAL( &( pxReadyTasksLists[ 2 ] ), listLIST_ITEM_CONTAINER( &( pxHolder->xStateListItem ) ) );

    /* The give lowers the held count in the queue critical section first. */
    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskDecrementMutexHeldCount( xTaskHandles[ 1 ] ) );

    ulKernelTaskLockTakes = 0U;
    vGranularLocksSetGetSpinlockHook( prvCountKernelTaskLockTakes );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityDisinherit( xTaskHandles[ 1 ] ) );
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_GREATER_OR_EQUAL_UINT32( 1U, ulKernelTaskLockTakes );
    TEST_ASSERT_EQUAL( 0U, xTaskSpinlock.uxLockCount );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxBasePriority );
    TEST_ASSERT_EQUAL( 0U, pxHolder->uxMutexesHeld );
    TEST_ASSERT_EQUAL( &( pxReadyTasksLists[ 1 ] ), listLIST_ITEM_CONTAINER( &( pxHolder->xStateListItem ) ) );
}

/**
 * @brief A mutex holder that did not inherit a priority gives the mutex
 * without the kernel lock.
 *
 * The give takes no kernel task spinlock, leaves the holder in the ready list
 * of its priority, and reports no yield.
 */
void test_granular_locks_priority_disinherit_not_inherited_takes_no_kernel_lock( void )
{
    SemaphoreHandle_t xMutex = xSemaphoreCreateMutex();
    BaseType_t xHolderCore;
    TCB_t * pxHolder;

    TEST_ASSERT_NOT_NULL( xMutex );

    /* A task of priority 1 for every core. */
    ( void ) prvStart( 1, 1, configNUMBER_OF_CORES - 1U );
    pxHolder = ( TCB_t * ) xTaskHandles[ 1 ];
    xHolderCore = pxHolder->xTaskRunState;
    TEST_ASSERT_TRUE( ( xHolderCore >= 0 ) && ( xHolderCore < configNUMBER_OF_CORES ) );

    vSetCurrentCore( xHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutex, 0 ) );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxMutexesHeld );

    /* The give lowers the held count in the queue critical section first. */
    TEST_ASSERT_EQUAL( pdFALSE, xTaskDecrementMutexHeldCount( xTaskHandles[ 1 ] ) );

    ulKernelTaskLockTakes = 0U;
    vGranularLocksSetGetSpinlockHook( prvCountKernelTaskLockTakes );
    TEST_ASSERT_EQUAL( pdFALSE, xTaskPriorityDisinherit( xTaskHandles[ 1 ] ) );
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL_UINT32( 0U, ulKernelTaskLockTakes );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxHolder->uxBasePriority );
    TEST_ASSERT_EQUAL( 0U, pxHolder->uxMutexesHeld );
    TEST_ASSERT_EQUAL( &( pxReadyTasksLists[ 1 ] ), listLIST_ITEM_CONTAINER( &( pxHolder->xStateListItem ) ) );
}

/* The value that the FromISR mask fake of the sleep mode case returns. */
#define TEST_SAVED_INTERRUPT_STATUS    ( ( UBaseType_t ) 0x5AU )

static void prvCountKernelLockTakes( BaseType_t xCoreID,
                                     portSPINLOCK_TYPE * pxSpinlock )
{
    ( void ) xCoreID;

    if( pxSpinlock == &xTaskSpinlock )
    {
        ulKernelTaskLockTakes++;
    }
    else if( pxSpinlock == &xISRSpinlock )
    {
        ulKernelISRLockTakes++;
    }
}

static void prvCountInterruptEnables( void )
{
    ulInterruptEnables++;
}

static void prvCountYields( int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    ulYields++;
}

static UBaseType_t prvCountMaskSets( int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    ulMaskSets++;

    return TEST_SAVED_INTERRUPT_STATUS;
}

static void prvCountMaskClears( UBaseType_t uxNewMaskValue,
                                int cmock_num_calls )
{
    ( void ) cmock_num_calls;
    ulMaskClears++;
    uxLastMaskCleared = uxNewMaskValue;
}

/**
 * @brief eTaskConfirmSleepModeStatus() keeps the interrupt mask of its caller
 * and does not yield.
 *
 * The caller suspended the scheduler and disabled interrupts, as the tickless
 * idle path does before it calls the function, and a yield of its core is
 * pending. The function takes the kernel ISR lock with a FromISR mask and
 * restores that mask, so interrupts stay disabled, no yield is taken, and the
 * pending yield makes it return eAbortSleep.
 */
void test_granular_locks_confirm_sleep_mode_status_keeps_caller_interrupt_mask( void )
{
    BaseType_t xCore;
    UBaseType_t uxNestingOnEntry;
    eSleepModeStatus eStatus;

    xCore = prvStart( 1, 1, configNUMBER_OF_CORES - 1U );

    ulAssertFailures = 0U;
    vFakeAssert_StubWithCallback( prvCountAssertFailures );

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    portDISABLE_INTERRUPTS();
    xYieldPendings[ xCore ] = pdTRUE;
    uxNestingOnEntry = portGET_CRITICAL_NESTING_COUNT( xCore );

    ulKernelTaskLockTakes = 0U;
    ulKernelISRLockTakes = 0U;
    ulInterruptEnables = 0U;
    ulYields = 0U;
    ulMaskSets = 0U;
    ulMaskClears = 0U;
    uxLastMaskCleared = 0U;
    vGranularLocksSetGetSpinlockHook( prvCountKernelLockTakes );
    vGranularLocksSetEnableInterruptsHook( prvCountInterruptEnables );
    vFakePortYield_Stub( prvCountYields );
    ulFakePortSetInterruptMaskFromISR_Stub( prvCountMaskSets );
    vFakePortClearInterruptMaskFromISR_Stub( prvCountMaskClears );

    eStatus = eTaskConfirmSleepModeStatus();

    vGranularLocksSetGetSpinlockHook( NULL );
    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL_UINT32( 0U, ulInterruptEnables );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulYields );
    TEST_ASSERT_EQUAL( eAbortSleep, eStatus );
    TEST_ASSERT_EQUAL_UINT32( 1U, ulMaskSets );
    TEST_ASSERT_EQUAL_UINT32( 1U, ulMaskClears );
    TEST_ASSERT_EQUAL( TEST_SAVED_INTERRUPT_STATUS, uxLastMaskCleared );
    TEST_ASSERT_EQUAL_UINT32( 1U, ulKernelISRLockTakes );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulKernelTaskLockTakes );
    TEST_ASSERT_EQUAL( 0U, xISRSpinlock.uxLockCount );
    TEST_ASSERT_EQUAL( uxNestingOnEntry, portGET_CRITICAL_NESTING_COUNT( xCore ) );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulAssertFailures );

    xYieldPendings[ xCore ] = pdFALSE;
    portENABLE_INTERRUPTS();
    ( void ) xTaskResumeAll();
}

/**
 * @brief eTaskConfirmSleepModeStatus() asserts that the calling core suspended
 * the scheduler.
 *
 * Another core suspended the scheduler, so the kernel task lock is not held by
 * the caller.
 */
void test_granular_locks_confirm_sleep_mode_status_asserts_scheduler_suspended_by_caller( void )
{
    BaseType_t xCore;
    BaseType_t xOtherCore;

    xCore = prvStart( 1, 1, configNUMBER_OF_CORES - 1U );
    xOtherCore = ( ( TCB_t * ) xTaskHandles[ 1 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xOtherCore >= 0 ) && ( xOtherCore != xCore ) );

    vSetCurrentCore( xOtherCore );
    vTaskSuspendAll();

    ulAssertFailures = 0U;
    vFakeAssert_StubWithCallback( prvCountAssertFailures );
    vSetCurrentCore( xCore );
    portDISABLE_INTERRUPTS();
    ( void ) eTaskConfirmSleepModeStatus();
    portENABLE_INTERRUPTS();

    TEST_ASSERT_GREATER_OR_EQUAL_UINT32( 1U, ulAssertFailures );
    TEST_ASSERT_TRUE( prvTasksAssertOn( "configASSERT( xSchedulerSuspendedFromCore == ( BaseType_t ) portGET_CORE_ID() );" ) );

    vSetCurrentCore( xOtherCore );
    ( void ) xTaskResumeAll();
}

/* The mutex holder, the queue whose ISR spinlock starts the suspension, and the
 * cores of the holder and of the suspending task, for
 * prvSuspendHolderInGiveHook(). */
static TCB_t * pxGiveHolder = NULL;
static Queue_t * pxGiveQueue = NULL;
static BaseType_t xGiveHolderCore = -1;
static BaseType_t xGiveSuspendCore = -1;
static BaseType_t xGiveSuspendRequested = pdFALSE;
static UBaseType_t uxGiveDeferredAfterRequest = 0U;
static BaseType_t xGiveHolderSuspendedInherited = pdFALSE;
static BaseType_t xGiveHookActive = pdFALSE;

/* The highest preemption count of the holder seen at an interrupt enable, for
 * prvRecordHolderCountHook(). */
static UBaseType_t uxGiveMaxCountAtEnable = 0U;

/* Records the highest preemption count of the holder at every interrupt
 * enable. The exit of the queue critical section of the give enables
 * interrupts before it enables preemption, so the count there is 2 when the
 * give keeps preemption disabled until the disinherit, and 1 otherwise. */
static void prvRecordHolderCountHook( void )
{
    if( pxGiveHolder->uxPreemptionDisable > uxGiveMaxCountAtEnable )
    {
        uxGiveMaxCountAtEnable = pxGiveHolder->uxPreemptionDisable;
    }
}

/* At every spinlock take, records whether the holder is in the suspended list
 * while its priority is still inherited. At the first take of the queue's ISR
 * spinlock by the holder's core, which is inside the critical section of the
 * give, another core suspends the holder. */
static void prvSuspendHolderInGiveHook( BaseType_t xCoreID,
                                        portSPINLOCK_TYPE * pxSpinlock )
{
    if( xGiveHookActive == pdFALSE )
    {
        xGiveHookActive = pdTRUE;

        if( ( listLIST_ITEM_CONTAINER( &( pxGiveHolder->xStateListItem ) ) == &xSuspendedTaskList ) &&
            ( pxGiveHolder->uxPriority != pxGiveHolder->uxBasePriority ) )
        {
            xGiveHolderSuspendedInherited = pdTRUE;
        }

        if( ( xGiveSuspendRequested == pdFALSE ) &&
            ( xCoreID == xGiveHolderCore ) &&
            ( pxSpinlock == ( portSPINLOCK_TYPE * ) &( pxGiveQueue->xISRSpinlock ) ) )
        {
            xGiveSuspendRequested = pdTRUE;
            vSetCurrentCore( xGiveSuspendCore );
            vTaskSuspend( ( TaskHandle_t ) pxGiveHolder );
            uxGiveDeferredAfterRequest = pxGiveHolder->uxDeferredStateChange;
            vSetCurrentCore( xGiveHolderCore );
        }

        xGiveHookActive = pdFALSE;
    }
}

/**
 * @brief Another core suspends a mutex holder while the holder gives back a
 * mutex whose waiter raised its priority. The suspension is deferred, and it is
 * carried out only after the holder has returned to its base priority.
 *
 * Task W of priority 1 holds a mutex and task R of priority 3 blocks on it, so
 * W inherits priority 3. W gives the mutex. Inside the critical section of the
 * give, a third core suspends W, which defers the suspension because W runs
 * with preemption disabled. Every spinlock take records whether W is in the
 * suspended list at the inherited priority.
 *
 * Passing means the suspension was deferred, W was never suspended at the
 * inherited priority, and W ends suspended at its base priority.
 */
void test_granular_locks_deferred_suspension_of_holder_after_disinherit( void )
{
    SemaphoreHandle_t xMutex;
    TCB_t * pxW;
    TCB_t * pxR;
    BaseType_t xCoreR;
    uint32_t i;

    xMutex = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutex );
    pxGiveQueue = ( Queue_t * ) xMutex;

    /* W of priority 1, R of priority 3, and a task of priority 1 for each
     * other core. */
    xTaskCreate( vSmpTestTask, "W", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );
    xTaskCreate( vSmpTestTask, "R", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ 1 ] );

    for( i = 2; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxW = ( TCB_t * ) xTaskHandles[ 0 ];
    pxR = ( TCB_t * ) xTaskHandles[ 1 ];
    pxGiveHolder = pxW;
    xGiveHolderCore = pxW->xTaskRunState;
    xCoreR = pxR->xTaskRunState;
    xGiveSuspendCore = ( ( TCB_t * ) xTaskHandles[ 2 ] )->xTaskRunState;
    TEST_ASSERT_TRUE( ( xGiveHolderCore >= 0 ) && ( xCoreR >= 0 ) && ( xGiveSuspendCore >= 0 ) );

    /* W takes the mutex. */
    vSetCurrentCore( xGiveHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutex, 0 ) );

    /* R blocks on the mutex as xQueueSemaphoreTake() does, which raises the
     * priority of W. */
    vSetCurrentCore( xCoreR );
    taskDATA_GROUP_LOCK( &( pxGiveQueue->xTaskSpinlock ) );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( pxGiveQueue->u.xSemaphore.xMutexHolder ) );
    vTaskPlaceOnEventList( &( pxGiveQueue->xTasksWaitingToReceive ), portMAX_DELAY );
    ( void ) taskDATA_GROUP_UNLOCK( &( pxGiveQueue->xTaskSpinlock ) );
    portYIELD_WITHIN_API();
    TEST_ASSERT_EQUAL( 3U, pxW->uxPriority );

    /* W gives the mutex, and the hook suspends W from the third core. */
    xGiveSuspendRequested = pdFALSE;
    uxGiveDeferredAfterRequest = 0U;
    xGiveHolderSuspendedInherited = pdFALSE;
    vSetCurrentCore( xGiveHolderCore );
    uxGiveMaxCountAtEnable = 0U;
    vGranularLocksSetGetSpinlockHook( prvSuspendHolderInGiveHook );
    vGranularLocksSetEnableInterruptsHook( prvRecordHolderCountHook );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutex ) );
    vGranularLocksSetEnableInterruptsHook( NULL );
    vGranularLocksSetGetSpinlockHook( NULL );

    TEST_ASSERT_EQUAL( 2U, uxGiveMaxCountAtEnable );
    TEST_ASSERT_EQUAL( pdTRUE, xGiveSuspendRequested );
    TEST_ASSERT_NOT_EQUAL( 0U, uxGiveDeferredAfterRequest );
    TEST_ASSERT_EQUAL( pdFALSE, xGiveHolderSuspendedInherited );
    TEST_ASSERT_EQUAL_PTR( &xSuspendedTaskList, listLIST_ITEM_CONTAINER( &( pxW->xStateListItem ) ) );
    TEST_ASSERT_EQUAL( 1U, pxW->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxW->uxDeferredStateChange );
    TEST_ASSERT_EQUAL( 0U, pxW->uxPreemptionDisable );
    TEST_ASSERT_NULL( xSemaphoreGetMutexHolder( xMutex ) );
}

/**
 * @brief A mutex holder with an inherited priority that holds two mutexes
 * gives the one it did not inherit through. That give does not lower its
 * priority and leaves preemption enabled at the exit of the queue critical
 * section. The give of the last mutex lowers the priority and keeps
 * preemption disabled until the disinherit.
 *
 * Task W of priority 1 holds mutexes A and B, and task R of priority 3 blocks
 * on A, so W inherits priority 3. W gives B, then A.
 */
void test_granular_locks_holder_of_two_mutexes_disables_preemption_on_last_give( void )
{
    SemaphoreHandle_t xMutexA;
    SemaphoreHandle_t xMutexB;
    Queue_t * pxQueueA;
    TCB_t * pxW;
    TCB_t * pxR;
    BaseType_t xCoreW;
    BaseType_t xCoreR;
    uint32_t i;

    xMutexA = xSemaphoreCreateMutex();
    xMutexB = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutexA );
    TEST_ASSERT_NOT_NULL( xMutexB );
    pxQueueA = ( Queue_t * ) xMutexA;

    /* W of priority 1, R of priority 3, and a task of priority 1 for each
     * other core. */
    xTaskCreate( vSmpTestTask, "W", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );
    xTaskCreate( vSmpTestTask, "R", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ 1 ] );

    for( i = 2; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxW = ( TCB_t * ) xTaskHandles[ 0 ];
    pxR = ( TCB_t * ) xTaskHandles[ 1 ];
    pxGiveHolder = pxW;
    xCoreW = pxW->xTaskRunState;
    xCoreR = pxR->xTaskRunState;
    TEST_ASSERT_TRUE( ( xCoreW >= 0 ) && ( xCoreR >= 0 ) );

    /* W takes both mutexes. */
    vSetCurrentCore( xCoreW );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutexA, 0 ) );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutexB, 0 ) );
    TEST_ASSERT_EQUAL( 2U, pxW->uxMutexesHeld );

    /* R blocks on A as xQueueSemaphoreTake() does, which raises the priority
     * of W. */
    vSetCurrentCore( xCoreR );
    taskDATA_GROUP_LOCK( &( pxQueueA->xTaskSpinlock ) );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( pxQueueA->u.xSemaphore.xMutexHolder ) );
    vTaskPlaceOnEventList( &( pxQueueA->xTasksWaitingToReceive ), portMAX_DELAY );
    ( void ) taskDATA_GROUP_UNLOCK( &( pxQueueA->xTaskSpinlock ) );
    portYIELD_WITHIN_API();
    TEST_ASSERT_EQUAL( 3U, pxW->uxPriority );

    /* W gives B. W still holds A, so its priority stays inherited. */
    vSetCurrentCore( xCoreW );
    uxGiveMaxCountAtEnable = 0U;
    vGranularLocksSetEnableInterruptsHook( prvRecordHolderCountHook );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutexB ) );
    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( 1U, uxGiveMaxCountAtEnable );
    TEST_ASSERT_EQUAL( 3U, pxW->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxW->uxMutexesHeld );
    TEST_ASSERT_EQUAL( 0U, pxW->uxPreemptionDisable );
    TEST_ASSERT_NULL( xSemaphoreGetMutexHolder( xMutexB ) );

    /* W gives A, its last mutex, and returns to its base priority. */
    uxGiveMaxCountAtEnable = 0U;
    vGranularLocksSetEnableInterruptsHook( prvRecordHolderCountHook );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutexA ) );
    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( 2U, uxGiveMaxCountAtEnable );
    TEST_ASSERT_EQUAL( 1U, pxW->uxPriority );
    TEST_ASSERT_EQUAL( 0U, pxW->uxMutexesHeld );
    TEST_ASSERT_EQUAL( 0U, pxW->uxPreemptionDisable );
}

/* The mutex that the holder gives, the mutex that the waiter times out on, the
 * waiter, and its core, for prvTimeoutOnOtherMutexHook(). */
static Queue_t * pxGivenQueue = NULL;
static Queue_t * pxWaitedQueue = NULL;
static TCB_t * pxTimeoutWaiter = NULL;
static BaseType_t xTimeoutWaiterCore = -1;
static BaseType_t xTimeoutDone = pdFALSE;
static UBaseType_t uxHeldCountAtTimeout = 0U;

/* At the first interrupt enable after the given mutex is released, which is in
 * the exit of the queue critical section of the give, the waiter times out on
 * the other mutex on its own core, as the timeout path of xQueueSemaphoreTake()
 * does it. */
static void prvTimeoutOnOtherMutexHook( void )
{
    BaseType_t xHolderCore;

    if( ( xTimeoutDone == pdFALSE ) && ( pxGivenQueue->u.xSemaphore.xMutexHolder == NULL ) )
    {
        xTimeoutDone = pdTRUE;
        xHolderCore = ( BaseType_t ) portGET_CORE_ID();
        uxHeldCountAtTimeout = pxGiveHolder->uxMutexesHeld;

        vSetCurrentCore( xTimeoutWaiterCore );
        taskDATA_GROUP_LOCK( &( pxWaitedQueue->xTaskSpinlock ) );
        ( void ) uxListRemove( &( pxTimeoutWaiter->xEventListItem ) );
        vTaskPriorityDisinheritAfterTimeout( ( TaskHandle_t ) pxGiveHolder, tskIDLE_PRIORITY );
        ( void ) taskDATA_GROUP_UNLOCK( &( pxWaitedQueue->xTaskSpinlock ) );
        vSetCurrentCore( xHolderCore );
    }
}

/**
 * @brief A waiter on one mutex of a holder of two mutexes times out on another
 * core while the holder gives the other mutex. The held count the timeout reads
 * no longer includes the given mutex, so the timeout returns the holder to its
 * base priority.
 *
 * Task H of priority 1 holds mutexes A and B, and task W of priority 3 blocks
 * on B, so H inherits priority 3. H gives A. In the exit of the queue critical
 * section of that give, after A is released, W times out on B on its own core.
 * H then holds only B and nothing waits for B, so the timeout lowers H to
 * priority 1.
 */
void test_granular_locks_waiter_timeout_during_give_of_other_mutex( void )
{
    SemaphoreHandle_t xMutexA;
    SemaphoreHandle_t xMutexB;
    TCB_t * pxH;
    uint32_t i;

    xMutexA = xSemaphoreCreateMutex();
    xMutexB = xSemaphoreCreateMutex();
    TEST_ASSERT_NOT_NULL( xMutexA );
    TEST_ASSERT_NOT_NULL( xMutexB );
    pxGivenQueue = ( Queue_t * ) xMutexA;
    pxWaitedQueue = ( Queue_t * ) xMutexB;

    /* H of priority 1, W of priority 3, and a task of priority 1 for each
     * other core. */
    xTaskCreate( vSmpTestTask, "H", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ 0 ] );
    xTaskCreate( vSmpTestTask, "W", configMINIMAL_STACK_SIZE, NULL, 3, &xTaskHandles[ 1 ] );

    for( i = 2; i < configNUMBER_OF_CORES; i++ )
    {
        xTaskCreate( vSmpTestTask, "SMP Task", configMINIMAL_STACK_SIZE, NULL, 1, &xTaskHandles[ i ] );
    }

    vTaskStartScheduler();

    pxH = ( TCB_t * ) xTaskHandles[ 0 ];
    pxTimeoutWaiter = ( TCB_t * ) xTaskHandles[ 1 ];
    pxGiveHolder = pxH;
    xGiveHolderCore = pxH->xTaskRunState;
    xTimeoutWaiterCore = pxTimeoutWaiter->xTaskRunState;
    TEST_ASSERT_TRUE( ( xGiveHolderCore >= 0 ) && ( xTimeoutWaiterCore >= 0 ) );

    /* H takes both mutexes. */
    vSetCurrentCore( xGiveHolderCore );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutexA, 0 ) );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreTake( xMutexB, 0 ) );

    /* W blocks on B as xQueueSemaphoreTake() does, which raises the priority
     * of H. */
    vSetCurrentCore( xTimeoutWaiterCore );
    taskDATA_GROUP_LOCK( &( pxWaitedQueue->xTaskSpinlock ) );
    TEST_ASSERT_EQUAL( pdTRUE, xTaskPriorityInherit( pxWaitedQueue->u.xSemaphore.xMutexHolder ) );
    vTaskPlaceOnEventList( &( pxWaitedQueue->xTasksWaitingToReceive ), portMAX_DELAY );
    ( void ) taskDATA_GROUP_UNLOCK( &( pxWaitedQueue->xTaskSpinlock ) );
    portYIELD_WITHIN_API();
    TEST_ASSERT_EQUAL( 3U, pxH->uxPriority );

    /* H gives A, and the hook times W out on B. */
    xTimeoutDone = pdFALSE;
    uxHeldCountAtTimeout = 0U;
    vSetCurrentCore( xGiveHolderCore );
    vGranularLocksSetEnableInterruptsHook( prvTimeoutOnOtherMutexHook );
    TEST_ASSERT_EQUAL( pdPASS, xSemaphoreGive( xMutexA ) );
    vGranularLocksSetEnableInterruptsHook( NULL );

    TEST_ASSERT_EQUAL( pdTRUE, xTimeoutDone );
    TEST_ASSERT_EQUAL( 1U, uxHeldCountAtTimeout );
    TEST_ASSERT_EQUAL( 1U, pxH->uxPriority );
    TEST_ASSERT_EQUAL( 1U, pxH->uxMutexesHeld );
    TEST_ASSERT_EQUAL_PTR( pxH, xSemaphoreGetMutexHolder( xMutexB ) );
}
