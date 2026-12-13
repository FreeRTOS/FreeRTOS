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

/* The lock order check turned off, configCHECK_DATA_GROUP_LOCK_ORDER 0. The
 * calls that assert with the check on do not assert. */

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

/* The failed assertions of tasks.c since the last reset. */
static uint32_t ulTasksAssertFailures = 0U;

/* ============================  Unity Fixtures  ============================ */

static void prvCountTasksAssertFailures( bool x,
                                         char * file,
                                         int line,
                                         int cmock_num_calls )
{
    ( void ) line;
    ( void ) cmock_num_calls;

    if( ( x == false ) && ( strstr( file, "tasks.c" ) != NULL ) )
    {
        ulTasksAssertFailures++;
    }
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
 * @brief With the check off, data group calls by the core that suspended the
 * scheduler do not assert.
 */
void test_granular_locks_lock_order_check_off( void )
{
    portSPINLOCK_TYPE xLockA = portINIT_SPINLOCK_STATIC;
    QueueHandle_t xQueue = xQueueCreate( 2, sizeof( uint32_t ) );
    EventGroupHandle_t xEventGroup = xEventGroupCreate();
    uint32_t ulValue = 1U;
    BaseType_t xCore = prvStart();

    TEST_ASSERT_EQUAL( 0, configCHECK_DATA_GROUP_LOCK_ORDER );

    vSetCurrentCore( xCore );
    taskDATA_GROUP_LOCK( &xLockA );
    vTaskSuspendAll();
    ( void ) xQueueSend( xQueue, &ulValue, 0 );
    ( void ) xEventGroupSetBits( xEventGroup, 0x1 );
    ( void ) xTaskResumeAll();
    ( void ) taskDATA_GROUP_UNLOCK( &xLockA );

    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
}

/**
 * @brief With the check off, the kernel critical section inside a data group
 * critical section does not assert.
 */
void test_granular_locks_kernel_critical_in_data_group_critical_check_off( void )
{
    portSPINLOCK_TYPE xTaskLock = portINIT_SPINLOCK_STATIC;
    portSPINLOCK_TYPE xISRLock = portINIT_SPINLOCK_STATIC;
    BaseType_t xCore = prvStart();

    TEST_ASSERT_EQUAL( 0, configCHECK_DATA_GROUP_LOCK_ORDER );

    vSetCurrentCore( xCore );
    taskDATA_GROUP_ENTER_CRITICAL( &xTaskLock, &xISRLock );
    vTaskEnterCritical();
    vTaskExitCritical();
    taskDATA_GROUP_EXIT_CRITICAL( &xTaskLock, &xISRLock );

    TEST_ASSERT_EQUAL_UINT32( 0U, ulTasksAssertFailures );
}
