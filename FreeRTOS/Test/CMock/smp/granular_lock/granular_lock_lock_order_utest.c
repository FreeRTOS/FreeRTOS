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

/* The lock order check, configCHECK_DATA_GROUP_LOCK_ORDER. A core that has
 * suspended the scheduler holds the kernel task spinlock, so a data group lock
 * that it takes is the reverse of the order data groups use. The check asserts
 * at that data group entry. configASSERT() is defined in this suite, so the
 * check is on by default. */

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

/* ===========================  STATIC VARIABLES  =========================== */

static TaskHandle_t xTaskHandles[ configNUMBER_OF_CORES ] = { NULL };

/* The failed assertions of tasks.c since the last reset, and the lines of the
 * first TEST_MAX_ASSERT_LINES of them. */
#define TEST_MAX_ASSERT_LINES    8U
static uint32_t ulTasksAssertFailures = 0U;
static const char * pcTasksAssertFile = NULL;
static int lTasksAssertLines[ TEST_MAX_ASSERT_LINES ];

/* ============================  Unity Fixtures  ============================ */

static void prvCountTasksAssertFailures( bool x,
                                         char * file,
                                         int line,
                                         int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    if( ( x == false ) && ( strstr( file, "tasks.c" ) != NULL ) )
    {
        if( ulTasksAssertFailures < TEST_MAX_ASSERT_LINES )
        {
            pcTasksAssertFile = file;
            lTasksAssertLines[ ulTasksAssertFailures ] = line;
        }

        ulTasksAssertFailures++;
    }
}

/* Returns pdTRUE if one of the recorded failed assertions of tasks.c is the
 * data group lock order check. */
static BaseType_t prvLockOrderCheckAsserted( void )
{
    uint32_t i;

    for( i = 0; ( i < ulTasksAssertFailures ) && ( i < TEST_MAX_ASSERT_LINES ); i++ )
    {
        if( xGranularLocksSourceLineHolds( pcTasksAssertFile, lTasksAssertLines[ i ], "taskCHECK_DATA_GROUP_LOCK_ORDER();" ) == pdTRUE )
        {
            return pdTRUE;
        }
    }

    return pdFALSE;
}

/*! called before each testcase */
void setUp( void )
{
    granularLocksSetUp();
    vFakeAssert_StubWithCallback( prvCountTasksAssertFailures );
    vFakePortAssertIfInterruptPriorityInvalid_Ignore();
    ulTasksAssertFailures = 0U;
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

/* Starts the scheduler with one task on every core and returns the core of
 * the first task. */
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
    ulTasksAssertFailures = 0U;

    return xCore;
}

/* ==============================  Test Cases  ============================== */

/**
 * @brief A queue send, a data group critical section, by the core that
 * suspended the scheduler asserts.
 */
void test_granular_locks_lock_order_check_queue_send_in_suspension( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    uint32_t ulValue = 1U;
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    ( void ) xQueueSend( xQueue, &ulValue, 0 );
    TEST_ASSERT_GREATER_THAN_UINT32( 0U, ulTasksAssertFailures );
    TEST_ASSERT_TRUE( prvLockOrderCheckAsserted() );
    ( void ) xTaskResumeAll();
}

/**
 * @brief Setting event group bits, a data group lock, by the core that
 * suspended the scheduler asserts.
 */
void test_granular_locks_lock_order_check_event_group_set_bits_in_suspension( void )
{
    EventGroupHandle_t xEventGroup = xEventGroupCreate();
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    ( void ) xEventGroupSetBits( xEventGroup, 0x1 );
    TEST_ASSERT_GREATER_THAN_UINT32( 0U, ulTasksAssertFailures );
    TEST_ASSERT_TRUE( prvLockOrderCheckAsserted() );
    ( void ) xTaskResumeAll();
}

/**
 * @brief A suspension inside data group lock A, followed by data group B,
 * takes A, the kernel's lock and B. B before the kernel's lock elsewhere
 * makes it the reverse order, so the entry to B asserts.
 */
void test_granular_locks_lock_order_check_second_data_group_in_suspension( void )
{
    portSPINLOCK_TYPE xLockA = portINIT_SPINLOCK_STATIC;
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    uint32_t ulValue = 1U;
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    taskDATA_GROUP_LOCK( &xLockA );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
    vTaskSuspendAll();
    ( void ) xQueueSend( xQueue, &ulValue, 0 );
    TEST_ASSERT_GREATER_THAN_UINT32( 0U, ulTasksAssertFailures );
    TEST_ASSERT_TRUE( prvLockOrderCheckAsserted() );
    ( void ) xTaskResumeAll();
    ( void ) taskDATA_GROUP_UNLOCK( &xLockA );
}

/**
 * @brief Data group calls with no suspension, and after the suspension ends,
 * do not assert.
 */
void test_granular_locks_lock_order_check_silent_outside_suspension( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    EventGroupHandle_t xEventGroup = xEventGroupCreate();
    uint32_t ulValue = 1U;
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    ( void ) xQueueSend( xQueue, &ulValue, 0 );
    ( void ) xEventGroupSetBits( xEventGroup, 0x1 );

    vTaskSuspendAll();
    ( void ) xTaskResumeAll();

    ( void ) xQueueReceive( xQueue, &ulValue, 0 );
    ( void ) xEventGroupClearBits( xEventGroup, 0x1 );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
}

/**
 * @brief A data group call by a core while another core has suspended the
 * scheduler does not assert. That core waits for the kernel's lock in the
 * right order.
 */
void test_granular_locks_lock_order_check_silent_on_other_core( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    uint32_t ulValue = 1U;
    BaseType_t xCore = prvStart();
    BaseType_t xOtherCore = ( xCore + 1 ) % configNUMBER_OF_CORES;

    vSetCurrentCore( xCore );
    vTaskSuspendAll();

    vSetCurrentCore( xOtherCore );
    ( void ) xQueueSend( xQueue, &ulValue, 0 );
    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );

    vSetCurrentCore( xCore );
    ( void ) xTaskResumeAll();
}

/**
 * @brief A queue read in a suspension asserts only if the port keeps the
 * default base type critical section, which granular locks replace by the
 * queue's data group critical section. A port that defines its own takes no
 * data group lock, so the read cannot close the cycle and does not assert.
 */
void test_granular_locks_lock_order_check_base_type_read( void )
{
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    BaseType_t xCore = prvStart();

    vSetCurrentCore( xCore );
    vTaskSuspendAll();
    ( void ) uxQueueMessagesWaiting( xQueue );
    TEST_ASSERT_EQUAL_UINT32( portBASE_TYPE_CRITICAL_IS_DEFAULT, ulTasksAssertFailures );
    ( void ) xTaskResumeAll();
}
