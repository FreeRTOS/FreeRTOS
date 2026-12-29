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

/*! @file heap_3_utest.c */

/* C runtime includes. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* FreeRTOS includes. */
#include "FreeRTOS.h"

/* Test includes. */
#include "unity.h"
#include "../heap_utest_common.h"

/* Mock includes. */
#include "mock_task.h"
#include "mock_fake_assert.h"
#include "mock_fake_port.h"

/* ==========================  GLOBAL VARIABLES  =========================== */

/**
 * @brief The C library functions, which the Makefile wraps with the
 * __wrap_ functions below.
 */
void * __real_malloc( size_t xSize );
void * __real_realloc( void * pv,
                       size_t xSize );
void __real_free( void * pv );

/**
 * @brief Calls made to each C library function, and the arguments of the
 * most recent.
 */
static size_t xMallocCalls;
static size_t xReallocCalls;
static size_t xFreeCalls;
static void * pvLastPointer;
static size_t xLastSize;

/**
 * @brief Whether every call to a C library function was made with the
 * scheduler suspended.
 */
static BaseType_t xCalledWhileSuspended;

/**
 * @brief Make the next malloc() or realloc() fail.
 */
static BaseType_t xFailNextAllocation;

/* =========================  CALLBACK FUNCTIONS  ========================== */

static void prvRecordCall( size_t * pxCalls,
                           void * pv,
                           size_t xSize )
{
    ( *pxCalls )++;
    pvLastPointer = pv;
    xLastSize = xSize;

    if( xHeapTestSchedulerSuspended() == pdFALSE )
    {
        xCalledWhileSuspended = pdFALSE;
    }
}

void * __wrap_malloc( size_t xSize )
{
    void * pvReturn = NULL;

    prvRecordCall( &xMallocCalls, NULL, xSize );

    if( xFailNextAllocation == pdFALSE )
    {
        pvReturn = __real_malloc( xSize );
    }

    xFailNextAllocation = pdFALSE;

    return pvReturn;
}

void * __wrap_realloc( void * pv,
                       size_t xSize )
{
    void * pvReturn = NULL;

    prvRecordCall( &xReallocCalls, pv, xSize );

    if( xFailNextAllocation == pdFALSE )
    {
        pvReturn = __real_realloc( pv, xSize );
    }

    xFailNextAllocation = pdFALSE;

    return pvReturn;
}

void __wrap_free( void * pv )
{
    prvRecordCall( &xFreeCalls, pv, 0 );
    __real_free( pv );
}

/* ===========================  UNITY FIXTURES  ============================ */

void setUp( void )
{
    vHeapTestSetUp();

    xMallocCalls = 0;
    xReallocCalls = 0;
    xFreeCalls = 0;
    pvLastPointer = NULL;
    xLastSize = 0;
    xCalledWhileSuspended = pdTRUE;
    xFailNextAllocation = pdFALSE;
}

void tearDown( void )
{
    TEST_ASSERT_TRUE_MESSAGE( xCalledWhileSuspended, "C library called with the scheduler running." );
    vHeapTestTearDown();
}

void suiteSetUp()
{
}

int suiteTearDown( int numFailures )
{
    return numFailures;
}

/* =============================  TEST CASES  ============================== */

/**
 * @brief pvPortMalloc() returns the block allocated by malloc().
 */
void test_pvPortMalloc_CallsMalloc( void )
{
    void * pvBlock;

    pvBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_NOT_NULL( pvBlock );
    TEST_ASSERT_EQUAL( 1, xMallocCalls );
    TEST_ASSERT_EQUAL( heapUTEST_ALLOCATION_SIZE, xLastSize );
    TEST_ASSERT_EQUAL( 1, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pvBlock, xHeapTraceEvents[ 0 ].pvAddress );
    TEST_ASSERT_EQUAL( heapUTEST_ALLOCATION_SIZE, xHeapTraceEvents[ 0 ].xSize );

    vPortFree( pvBlock );
}

/**
 * @brief If malloc() fails, pvPortMalloc() returns NULL and calls the
 * malloc failed hook.
 */
void test_pvPortMalloc_FailureCallsHook( void )
{
    xFailNextAllocation = pdTRUE;

    TEST_ASSERT_NULL( pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
}

/**
 * @brief vPortFree() passes the block to free().
 */
void test_vPortFree_CallsFree( void )
{
    void * pvBlock;

    pvBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    vHeapTestResetTrace();

    vPortFree( pvBlock );

    TEST_ASSERT_EQUAL( 1, xFreeCalls );
    TEST_ASSERT_EQUAL_PTR( pvBlock, pvLastPointer );
    TEST_ASSERT_EQUAL( 1, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceFree, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pvBlock, xHeapTraceEvents[ 0 ].pvAddress );
}

/**
 * @brief Freeing NULL does not call free().
 */
void test_vPortFree_NullDoesNothing( void )
{
    vPortFree( NULL );

    TEST_ASSERT_EQUAL( 0, xFreeCalls );
    TEST_ASSERT_EQUAL( 0, xHeapTraceEventCount );
}

/**
 * @brief heap_3 has no state of its own to reset.
 */
void test_vPortHeapResetState_DoesNothing( void )
{
    vPortHeapResetState();

    TEST_ASSERT_EQUAL( 0, xMallocCalls + xReallocCalls + xFreeCalls );
}
