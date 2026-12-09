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

/* ===========================  pvPortRealloc()  =========================== */

/**
 * @brief A NULL pointer is passed on to realloc(), which allocates.
 */
void test_pvPortRealloc_NullPointerAllocates( void )
{
    void * pvBlock;

    pvBlock = pvPortRealloc( NULL, heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_NOT_NULL( pvBlock );
    TEST_ASSERT_EQUAL( 1, xReallocCalls );
    TEST_ASSERT_NULL( pvLastPointer );
    TEST_ASSERT_EQUAL( heapUTEST_ALLOCATION_SIZE, xLastSize );

    /* Nothing was freed, so only the allocation is traced. */
    TEST_ASSERT_EQUAL( 1, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pvBlock, xHeapTraceEvents[ 0 ].pvAddress );

    vPortFree( pvBlock );
}

/**
 * @brief A size of zero frees the block and returns NULL, without leaving
 * it to the C library, whose behaviour then is implementation defined.
 */
void test_pvPortRealloc_ZeroSizeFrees( void )
{
    void * pvBlock;

    pvBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_NULL( pvPortRealloc( pvBlock, 0 ) );
    TEST_ASSERT_EQUAL( 0, xReallocCalls );
    TEST_ASSERT_EQUAL( 1, xFreeCalls );
    TEST_ASSERT_EQUAL_PTR( pvBlock, pvLastPointer );
    TEST_ASSERT_EQUAL( 0, xMallocFailedHookCount );
}

/**
 * @brief The block is resized by realloc(), and traced as a free of the old
 * block and an allocation of the new.
 */
void test_pvPortRealloc_CallsRealloc( void )
{
    uint8_t * pucBlock;
    uint8_t * pucReturn;

    pucBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    vHeapTestFill( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
    vHeapTestResetTrace();

    pucReturn = pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_NOT_NULL( pucReturn );
    TEST_ASSERT_EQUAL( 1, xReallocCalls );
    TEST_ASSERT_EQUAL_PTR( pucBlock, pvLastPointer );
    TEST_ASSERT_EQUAL( 2 * heapUTEST_ALLOCATION_SIZE, xLastSize );
    vHeapTestAssertFilled( pucReturn, heapUTEST_ALLOCATION_SIZE, 0x20 );

    TEST_ASSERT_EQUAL( 2, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceFree, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucBlock, xHeapTraceEvents[ 0 ].pvAddress );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 1 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucReturn, xHeapTraceEvents[ 1 ].pvAddress );
    TEST_ASSERT_EQUAL( 2 * heapUTEST_ALLOCATION_SIZE, xHeapTraceEvents[ 1 ].xSize );

    vPortFree( pucReturn );
}

/**
 * @brief If realloc() fails, NULL is returned, the malloc failed hook is
 * called and the block is left unchanged.
 */
void test_pvPortRealloc_FailureLeavesBlockUnchanged( void )
{
    uint8_t * pucBlock;

    pucBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    vHeapTestFill( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
    vHeapTestResetTrace();
    xFailNextAllocation = pdTRUE;

    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );

    /* The block was not freed, so only the failed allocation is traced. */
    TEST_ASSERT_EQUAL( 1, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_NULL( xHeapTraceEvents[ 0 ].pvAddress );

    vPortFree( pucBlock );
}
