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

/*! @file heap_utest_common.c */

/* C runtime includes. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* FreeRTOS includes. */
#include "FreeRTOS.h"

/* Test includes. */
#include "unity.h"
#include "heap_utest_common.h"

/* Mock includes. */
#include "mock_task.h"
#include "mock_fake_assert.h"
#include "mock_fake_port.h"

/* ============================  GLOBAL VARIABLES =========================== */

size_t xMallocFailedHookCount = 0;
size_t xAssertionFailedCount = 0;
HeapTraceEvent_t xHeapTraceEvents[ heapUTEST_MAX_TRACE_EVENTS ];
size_t xHeapTraceEventCount = 0;

/**
 * @brief Depth of vTaskSuspendAll() calls not yet matched by xTaskResumeAll().
 */
static BaseType_t xSuspendDepth = 0;

/* ==========================  CALLBACK FUNCTIONS =========================== */

void vApplicationMallocFailedHook( void )
{
    xMallocFailedHookCount++;
}

static void prvFakeAssertStub( bool x,
                               char * file,
                               int line,
                               int cmock_num_calls )
{
    ( void ) file;
    ( void ) line;
    ( void ) cmock_num_calls;

    if( !x )
    {
        xAssertionFailedCount++;
    }
}

static void prvSuspendAllStub( int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    xSuspendDepth++;
}

static BaseType_t prvResumeAllStub( int cmock_num_calls )
{
    ( void ) cmock_num_calls;

    TEST_ASSERT_GREATER_THAN_MESSAGE( 0, xSuspendDepth, "xTaskResumeAll() called without vTaskSuspendAll()." );
    xSuspendDepth--;

    return pdFALSE;
}

static void prvRecordTraceEvent( HeapTraceType_t eType,
                                 void * pvAddress,
                                 size_t xSize )
{
    if( xHeapTraceEventCount < heapUTEST_MAX_TRACE_EVENTS )
    {
        xHeapTraceEvents[ xHeapTraceEventCount ].eType = eType;
        xHeapTraceEvents[ xHeapTraceEventCount ].pvAddress = pvAddress;
        xHeapTraceEvents[ xHeapTraceEventCount ].xSize = xSize;
    }

    xHeapTraceEventCount++;
}

void vHeapTestTraceMalloc( void * pvAddress,
                           size_t xSize )
{
    prvRecordTraceEvent( eHeapTraceMalloc, pvAddress, xSize );
}

void vHeapTestTraceFree( void * pvAddress,
                         size_t xSize )
{
    prvRecordTraceEvent( eHeapTraceFree, pvAddress, xSize );
}

/* ============================  HELPER FUNCTIONS =========================== */

void vHeapTestSetUp( void )
{
    xMallocFailedHookCount = 0;
    xAssertionFailedCount = 0;
    xSuspendDepth = 0;
    vHeapTestResetTrace();

    mock_task_Init();
    mock_fake_assert_Init();
    mock_fake_port_Init();

    vTaskSuspendAll_StubWithCallback( prvSuspendAllStub );
    xTaskResumeAll_StubWithCallback( prvResumeAllStub );
    vFakeAssert_StubWithCallback( prvFakeAssertStub );
    vFakePortEnterCriticalSection_Ignore();
    vFakePortExitCriticalSection_Ignore();

    vPortHeapResetState();
}

void vHeapTestTearDown( void )
{
    TEST_ASSERT_EQUAL_MESSAGE( 0, xSuspendDepth, "vTaskSuspendAll() not matched by xTaskResumeAll()." );
    TEST_ASSERT_EQUAL_MESSAGE( 0, xAssertionFailedCount, "Assertion check failed in code." );

    mock_task_Verify();
    mock_task_Destroy();

    mock_fake_assert_Verify();
    mock_fake_assert_Destroy();

    mock_fake_port_Verify();
    mock_fake_port_Destroy();
}

void vHeapTestResetTrace( void )
{
    xHeapTraceEventCount = 0;
}

BaseType_t xHeapTestSchedulerSuspended( void )
{
    return ( xSuspendDepth > 0 ) ? pdTRUE : pdFALSE;
}

void * pvHeapTestCorruptBlock( void )
{
    static uint8_t ucCorruptBlock[ heapUTEST_HEADER_SIZE + heapUTEST_ALLOCATION_SIZE ] __attribute__( ( aligned( portBYTE_ALIGNMENT ) ) );

    /* The header is a pointer followed by a size, as in BlockLink_t. */
    *( ( void ** ) ucCorruptBlock ) = ucCorruptBlock;
    *( ( size_t * ) ( ucCorruptBlock + sizeof( void * ) ) ) = sizeof( ucCorruptBlock ) | ~( SIZE_MAX >> 1 );

    return ucCorruptBlock + heapUTEST_HEADER_SIZE;
}

void vHeapTestFill( void * pvBuffer,
                    size_t xLength,
                    uint8_t ucSeed )
{
    uint8_t * pucBuffer = pvBuffer;
    size_t x;

    for( x = 0; x < xLength; x++ )
    {
        pucBuffer[ x ] = ( uint8_t ) ( ucSeed + ( x * 7U ) );
    }
}

void vHeapTestAssertFilled( const void * pvBuffer,
                            size_t xLength,
                            uint8_t ucSeed )
{
    const uint8_t * pucBuffer = pvBuffer;
    size_t x;

    for( x = 0; x < xLength; x++ )
    {
        TEST_ASSERT_EQUAL_HEX8_MESSAGE( ( uint8_t ) ( ucSeed + ( x * 7U ) ), pucBuffer[ x ], "Block contents changed." );
    }
}
