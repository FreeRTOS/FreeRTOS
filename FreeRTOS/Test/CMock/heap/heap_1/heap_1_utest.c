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

/*! @file heap_1_utest.c */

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
 * @brief Space available in an empty heap.  heap_1 gives up
 * portBYTE_ALIGNMENT bytes so that it can align the start of the heap.
 */
#define heapUTEST_HEAP_1_SIZE    ( configTOTAL_HEAP_SIZE - portBYTE_ALIGNMENT )

/**
 * @brief heap_1 has no headers, so a block is just the request rounded up to
 * portBYTE_ALIGNMENT.
 */
#define heapUTEST_ALIGNED_SIZE( x )    ( ( ( x ) + portBYTE_ALIGNMENT_MASK ) & ~( ( size_t ) portBYTE_ALIGNMENT_MASK ) )

/* ===========================  UNITY FIXTURES  ============================ */

void setUp( void )
{
    vHeapTestSetUp();
}

void tearDown( void )
{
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
 * @brief Blocks are aligned and laid out one after another, each the size of
 * the request rounded up to portBYTE_ALIGNMENT.
 */
void test_pvPortMalloc_AlignsAndPacksBlocks( void )
{
    uint8_t * pucPrevious;
    uint8_t * pucReturn;
    size_t xSize;

    TEST_ASSERT_EQUAL( heapUTEST_HEAP_1_SIZE, xPortGetFreeHeapSize() );

    pucPrevious = pvPortMalloc( 1 );
    TEST_ASSERT_NOT_NULL( pucPrevious );
    TEST_ASSERT_EQUAL( 0, ( ( size_t ) pucPrevious ) & portBYTE_ALIGNMENT_MASK );
    TEST_ASSERT_EQUAL( heapUTEST_HEAP_1_SIZE - portBYTE_ALIGNMENT, xPortGetFreeHeapSize() );

    for( xSize = 2; xSize <= ( 2 * portBYTE_ALIGNMENT ) + 1; xSize++ )
    {
        pucReturn = pvPortMalloc( xSize );

        TEST_ASSERT_EQUAL_PTR( pucPrevious + heapUTEST_ALIGNED_SIZE( xSize - 1 ), pucReturn );
        pucPrevious = pucReturn;
    }
}

/**
 * @brief A request for zero bytes fails.
 */
void test_pvPortMalloc_ZeroSizeFails( void )
{
    TEST_ASSERT_NULL( pvPortMalloc( 0 ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
}

/**
 * @brief Requests that overflow when aligned, or when added to the space
 * already used, fail.
 */
void test_pvPortMalloc_InvalidSizeFails( void )
{
    TEST_ASSERT_NOT_NULL( pvPortMalloc( 1 ) );

    TEST_ASSERT_NULL( pvPortMalloc( SIZE_MAX ) );
    TEST_ASSERT_NULL( pvPortMalloc( SIZE_MAX - portBYTE_ALIGNMENT_MASK ) );
    TEST_ASSERT_EQUAL( 2, xMallocFailedHookCount );
    TEST_ASSERT_EQUAL( heapUTEST_HEAP_1_SIZE - portBYTE_ALIGNMENT, xPortGetFreeHeapSize() );
}

/**
 * @brief A request larger than the free space fails.
 */
void test_pvPortMalloc_FailsWhenTooLarge( void )
{
    TEST_ASSERT_NULL( pvPortMalloc( heapUTEST_HEAP_1_SIZE + 1 ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
    TEST_ASSERT_EQUAL( heapUTEST_HEAP_1_SIZE, xPortGetFreeHeapSize() );

    TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_HEAP_1_SIZE - portBYTE_ALIGNMENT ) );
}

/**
 * @brief Allocations are traced with their aligned size.
 */
void test_pvPortMalloc_TracesAllocations( void )
{
    uint8_t * pucReturn;

    pucReturn = pvPortMalloc( 1 );
    TEST_ASSERT_NULL( pvPortMalloc( 0 ) );

    TEST_ASSERT_EQUAL( 2, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucReturn, xHeapTraceEvents[ 0 ].pvAddress );
    TEST_ASSERT_EQUAL( portBYTE_ALIGNMENT, xHeapTraceEvents[ 0 ].xSize );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 1 ].eType );
    TEST_ASSERT_NULL( xHeapTraceEvents[ 1 ].pvAddress );
}

/**
 * @brief Freeing NULL is allowed.
 */
void test_vPortFree_NullDoesNothing( void )
{
    vPortFree( NULL );
}

/**
 * @brief heap_1 cannot free memory, so freeing a block asserts and leaves the
 * heap unchanged.
 */
void test_vPortFree_BlockAsserts( void )
{
    size_t xFreeBytes;
    void * pvBlock;

    pvBlock = pvPortMalloc( 1 );
    xFreeBytes = xPortGetFreeHeapSize();

    vPortFree( pvBlock );

    TEST_ASSERT_EQUAL( 1, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );

    xAssertionFailedCount = 0;
}

/**
 * @brief vPortInitialiseBlocks() empties the heap.
 */
void test_vPortInitialiseBlocks_EmptiesHeap( void )
{
    void * pvFirst;

    pvFirst = pvPortMalloc( 1 );
    TEST_ASSERT_NOT_NULL( pvPortMalloc( 1 ) );

    vPortInitialiseBlocks();

    TEST_ASSERT_EQUAL( heapUTEST_HEAP_1_SIZE, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pvFirst, pvPortMalloc( 1 ) );
}

/**
 * @brief vPortHeapResetState() empties the heap.
 */
void test_vPortHeapResetState_EmptiesHeap( void )
{
    void * pvFirst;

    pvFirst = pvPortMalloc( 1 );
    TEST_ASSERT_NOT_NULL( pvPortMalloc( 1 ) );

    vPortHeapResetState();

    TEST_ASSERT_EQUAL( heapUTEST_HEAP_1_SIZE, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pvFirst, pvPortMalloc( 1 ) );
}
