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

/*! @file heap_2_utest.c */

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
 * @brief Four adjacent blocks laid out by prvAllocateBlocks().  The tests
 * resize pucBlock, freeing pucBefore and pucAfter to make free neighbors.
 * pucGuard separates pucAfter from the free space that follows.
 */
static uint8_t * pucBefore;
static uint8_t * pucBlock;
static uint8_t * pucAfter;
static uint8_t * pucGuard;

/**
 * @brief Size of each of the blocks above.
 */
static const size_t xBlockSize = heapUTEST_BLOCK_SIZE( heapUTEST_ALLOCATION_SIZE );

/* ==========================  HELPER FUNCTIONS  =========================== */

static void prvAllocateBlocks( void )
{
    pucBefore = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucAfter = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucGuard = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_NOT_NULL( pucBefore );
    TEST_ASSERT_EQUAL_PTR( pucBefore + xBlockSize, pucBlock );
    TEST_ASSERT_EQUAL_PTR( pucBlock + xBlockSize, pucAfter );
    TEST_ASSERT_EQUAL_PTR( pucAfter + xBlockSize, pucGuard );

    vHeapTestFill( pucBefore, heapUTEST_ALLOCATION_SIZE, 0x10 );
    vHeapTestFill( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
    vHeapTestFill( pucAfter, heapUTEST_ALLOCATION_SIZE, 0x30 );
    vHeapTestFill( pucGuard, heapUTEST_ALLOCATION_SIZE, 0x40 );
}

/* Allocate all of the remaining free space, which must be a single block. */
static void prvExhaustHeap( void )
{
    TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_REQUEST_SIZE( xPortGetFreeHeapSize() ) ) );
    TEST_ASSERT_EQUAL( 0, xPortGetFreeHeapSize() );
}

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

/* ===========================  pvPortMalloc()  ============================ */

/**
 * @brief Blocks are aligned and laid out one after another, each holding the
 * request and a header, rounded up to portBYTE_ALIGNMENT.
 */
void test_pvPortMalloc_AlignsAndSizesBlocks( void )
{
    uint8_t * pucPrevious;
    uint8_t * pucReturn;
    size_t xFreeBytes;
    size_t xSize;

    pucPrevious = pvPortMalloc( 1 );
    TEST_ASSERT_NOT_NULL( pucPrevious );
    TEST_ASSERT_EQUAL( 0, ( ( size_t ) pucPrevious ) & portBYTE_ALIGNMENT_MASK );

    for( xSize = 2; xSize <= ( 2 * portBYTE_ALIGNMENT ) + 1; xSize++ )
    {
        xFreeBytes = xPortGetFreeHeapSize();
        pucReturn = pvPortMalloc( xSize );

        TEST_ASSERT_EQUAL_PTR( pucPrevious + heapUTEST_BLOCK_SIZE( xSize - 1 ), pucReturn );
        TEST_ASSERT_EQUAL( xFreeBytes - heapUTEST_BLOCK_SIZE( xSize ), xPortGetFreeHeapSize() );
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
 * @brief Requests that overflow once the header and alignment are added, or
 * that would set the allocated bit, fail.
 */
void test_pvPortMalloc_InvalidSizeFails( void )
{
    TEST_ASSERT_NULL( pvPortMalloc( SIZE_MAX ) );
    TEST_ASSERT_NULL( pvPortMalloc( SIZE_MAX - heapUTEST_HEADER_SIZE ) );
    TEST_ASSERT_NULL( pvPortMalloc( ( SIZE_MAX >> 1 ) + 1 ) );
    TEST_ASSERT_EQUAL( 3, xMallocFailedHookCount );
}

/**
 * @brief A request larger than the free space fails, and one that uses all
 * of it succeeds.
 */
void test_pvPortMalloc_FailsWhenTooLarge( void )
{
    size_t xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortMalloc( xFreeBytes ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );

    TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_REQUEST_SIZE( xFreeBytes ) ) );
    TEST_ASSERT_EQUAL( 0, xPortGetFreeHeapSize() );
}

/**
 * @brief A request fails if no single free block is large enough, even if
 * the total free space is.
 */
void test_pvPortMalloc_FailsWhenFragmented( void )
{
    prvAllocateBlocks();
    prvExhaustHeap();
    vPortFree( pucBefore );
    vPortFree( pucAfter );
    TEST_ASSERT_EQUAL( 2 * xBlockSize, xPortGetFreeHeapSize() );

    TEST_ASSERT_NULL( pvPortMalloc( heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
}

/**
 * @brief The smallest free block that is large enough is used, wherever it
 * is, and the excess is split off.
 */
void test_pvPortMalloc_UsesSmallestBlockLargeEnough( void )
{
    uint8_t * pucLarge;

    pucLarge = pvPortMalloc( 3 * heapUTEST_ALLOCATION_SIZE );
    prvAllocateBlocks();
    vPortFree( pucLarge );
    vPortFree( pucAfter );

    TEST_ASSERT_EQUAL_PTR( pucAfter, pvPortMalloc( 1 ) );
    TEST_ASSERT_EQUAL_PTR( pucAfter + heapUTEST_BLOCK_SIZE( 1 ), pvPortMalloc( 1 ) );
}

/**
 * @brief Excess of heapMINIMUM_BLOCK_SIZE or less is too small to split off,
 * so is allocated along with the block.
 */
void test_pvPortMalloc_KeepsExcessTooSmallToSplit( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBlock );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortMalloc( heapUTEST_REQUEST_SIZE( xBlockSize - heapUTEST_MINIMUM_BLOCK_SIZE ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes - xBlockSize, xPortGetFreeHeapSize() );
}

/**
 * @brief Allocations and frees are traced with the size of the block.
 */
void test_pvPortMalloc_TracesAllocationsAndFrees( void )
{
    uint8_t * pucReturn;

    pucReturn = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    vPortFree( pucReturn );
    TEST_ASSERT_NULL( pvPortMalloc( 0 ) );

    TEST_ASSERT_EQUAL( 3, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucReturn, xHeapTraceEvents[ 0 ].pvAddress );
    TEST_ASSERT_EQUAL( xBlockSize, xHeapTraceEvents[ 0 ].xSize );
    TEST_ASSERT_EQUAL( eHeapTraceFree, xHeapTraceEvents[ 1 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucReturn, xHeapTraceEvents[ 1 ].pvAddress );
    TEST_ASSERT_EQUAL( xBlockSize, xHeapTraceEvents[ 1 ].xSize );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 2 ].eType );
    TEST_ASSERT_NULL( xHeapTraceEvents[ 2 ].pvAddress );
}

/* =============================  vPortFree()  ============================= */

/**
 * @brief Freeing NULL does nothing.
 */
void test_vPortFree_NullDoesNothing( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();
    vHeapTestResetTrace();

    vPortFree( NULL );

    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL( 0, xHeapTraceEventCount );
}

/**
 * @brief Freed blocks are not merged with free blocks either side.
 */
void test_vPortFree_DoesNotMergeBlocks( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBefore );
    vPortFree( pucAfter );
    xFreeBytes = xPortGetFreeHeapSize();

    vPortFree( pucBlock );

    TEST_ASSERT_EQUAL( xFreeBytes + xBlockSize, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pvPortMalloc( heapUTEST_REQUEST_SIZE( 3 * xBlockSize ) ) );
}

/**
 * @brief Freeing a block twice asserts and leaves the heap unchanged.
 */
void test_vPortFree_FreedBlockAsserts( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBlock );
    xFreeBytes = xPortGetFreeHeapSize();

    vPortFree( pucBlock );

    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );

    xAssertionFailedCount = 0;
}

/**
 * @brief Freeing a block with a corrupt header asserts and leaves the heap
 * unchanged.
 */
void test_vPortFree_CorruptHeaderAsserts( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    vPortFree( pvHeapTestCorruptBlock() );

    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );

    xAssertionFailedCount = 0;
}

/**
 * @brief Freed memory is cleared when configHEAP_CLEAR_MEMORY_ON_FREE is 1.
 */
void test_vPortFree_ClearsMemory( void )
{
    size_t x;

    prvAllocateBlocks();

    vPortFree( pucBlock );

    for( x = 0; x < ( xBlockSize - heapUTEST_HEADER_SIZE ); x++ )
    {
        TEST_ASSERT_EQUAL_HEX8( 0, pucBlock[ x ] );
    }
}

/* ===========================  pvPortCalloc()  ============================ */

/**
 * @brief The allocated memory is cleared.
 */
void test_pvPortCalloc_ClearsMemory( void )
{
    uint8_t * pucReturn;
    size_t x;

    prvAllocateBlocks();
    vPortFree( pucBlock );

    /* Freeing cleared the block, so fill it again. */
    vHeapTestFill( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x50 );

    pucReturn = pvPortCalloc( 4, heapUTEST_ALLOCATION_SIZE / 4 );

    TEST_ASSERT_EQUAL_PTR( pucBlock, pucReturn );

    for( x = 0; x < heapUTEST_ALLOCATION_SIZE; x++ )
    {
        TEST_ASSERT_EQUAL_HEX8( 0, pucReturn[ x ] );
    }
}

/**
 * @brief A size that overflows fails without attempting an allocation.
 */
void test_pvPortCalloc_OverflowFails( void )
{
    TEST_ASSERT_NULL( pvPortCalloc( ( SIZE_MAX >> 1 ) + 1, 2 ) );
    TEST_ASSERT_NULL( pvPortCalloc( 2, ( SIZE_MAX >> 1 ) + 1 ) );
    TEST_ASSERT_EQUAL( 0, xMallocFailedHookCount );
}

/**
 * @brief An allocation that fails returns NULL.
 */
void test_pvPortCalloc_FailsWhenAllocationFails( void )
{
    TEST_ASSERT_NULL( pvPortCalloc( 1, configTOTAL_HEAP_SIZE ) );
    TEST_ASSERT_NULL( pvPortCalloc( 0, 1 ) );
    TEST_ASSERT_EQUAL( 2, xMallocFailedHookCount );
}

/* ==========================  Heap information  =========================== */

/**
 * @brief vPortInitialiseBlocks() has nothing to do.
 */
void test_vPortInitialiseBlocks_LeavesHeapUnchanged( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    vPortInitialiseBlocks();

    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pvPortMalloc( 1 ) );
}

/**
 * @brief vPortHeapResetState() empties the heap, which is initialised again
 * by the next allocation.
 */
void test_vPortHeapResetState_EmptiesHeap( void )
{
    size_t xFreeBytes = xPortGetFreeHeapSize();

    prvAllocateBlocks();

    vPortHeapResetState();

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL( xFreeBytes - xBlockSize, xPortGetFreeHeapSize() );
}

/* ===========================  pvPortRealloc()  =========================== */

/**
 * @brief A NULL pointer is allocated as pvPortMalloc() would.
 */
void test_pvPortRealloc_NullPointerAllocates( void )
{
    size_t xFreeBytes;
    uint8_t * pucReturn;

    /* Initialise the heap before measuring the free space. */
    vPortFree( pvPortMalloc( 1 ) );
    xFreeBytes = xPortGetFreeHeapSize();

    pucReturn = pvPortRealloc( NULL, heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_NOT_NULL( pucReturn );
    TEST_ASSERT_EQUAL( xFreeBytes - xBlockSize, xPortGetFreeHeapSize() );
}

/**
 * @brief A size of zero frees the block and returns NULL.
 */
void test_pvPortRealloc_ZeroSizeFrees( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, 0 ) );
    TEST_ASSERT_EQUAL( xFreeBytes + xBlockSize, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL( 0, xMallocFailedHookCount );
}

/**
 * @brief Resizing to the same size leaves the block as it is.
 */
void test_pvPortRealloc_SameSizeKeepsBlock( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
}

/**
 * @brief Shrinking by more than heapMINIMUM_BLOCK_SIZE splits off the excess,
 * which can then be allocated.
 */
void test_pvPortRealloc_ShrinkSplitsExcess( void )
{
    const size_t xNewBlockSize = xBlockSize - heapUTEST_MINIMUM_BLOCK_SIZE - portBYTE_ALIGNMENT;
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes + xBlockSize - xNewBlockSize, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ), 0x20 );

    /* The excess is the lowest free block, so is used first. */
    TEST_ASSERT_EQUAL_PTR( pucBlock + xNewBlockSize,
                           pvPortMalloc( heapUTEST_REQUEST_SIZE( xBlockSize - xNewBlockSize ) ) );
    vHeapTestAssertFilled( pucAfter, heapUTEST_ALLOCATION_SIZE, 0x30 );
}

/**
 * @brief Shrinking by heapMINIMUM_BLOCK_SIZE or less is too small to split, so
 * the block keeps its size.
 */
void test_pvPortRealloc_ShrinkKeepsExcessTooSmallToSplit( void )
{
    const size_t xNewBlockSize = xBlockSize - heapUTEST_MINIMUM_BLOCK_SIZE;
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ), 0x20 );
}

/**
 * @brief Shrinking does not use a following free block, which stays in the
 * free list.
 */
void test_pvPortRealloc_ShrinkLeavesFollowingBlockFree( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucAfter );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, 1 ) );
    TEST_ASSERT_EQUAL( xFreeBytes + xBlockSize - heapUTEST_BLOCK_SIZE( 1 ), xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucAfter, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief Growing into a following free block that is used up exactly
 * leaves the block in place.
 */
void test_pvPortRealloc_GrowIntoFollowingBlock( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucAfter );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes - xBlockSize, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
    vHeapTestAssertFilled( pucGuard, heapUTEST_ALLOCATION_SIZE, 0x40 );
}

/**
 * @brief Growing into a following free block larger than needed leaves the
 * block in place and returns the excess.
 */
void test_pvPortRealloc_GrowIntoFollowingBlockSplitsExcess( void )
{
    const size_t xNewBlockSize = ( 2 * xBlockSize ) - heapUTEST_MINIMUM_BLOCK_SIZE - portBYTE_ALIGNMENT;
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucAfter );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes - ( xNewBlockSize - xBlockSize ), xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );

    /* The excess is the smallest free block, so is the best fit. */
    TEST_ASSERT_EQUAL_PTR( pucBlock + xNewBlockSize, pvPortMalloc( 1 ) );
}

/**
 * @brief Growth that fits in the following free block does not use the
 * preceding one, so the block is not moved.
 */
void test_pvPortRealloc_GrowPrefersFollowingBlock( void )
{
    prvAllocateBlocks();
    vPortFree( pucBefore );
    vPortFree( pucAfter );

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) ) );
    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief Growth that does not fit after the block moves it down into the
 * preceding free block, keeping its contents and alignment.
 */
void test_pvPortRealloc_GrowIntoPrecedingBlock( void )
{
    size_t xFreeBytes;
    uint8_t * pucReturn;

    prvAllocateBlocks();
    vPortFree( pucBefore );
    xFreeBytes = xPortGetFreeHeapSize();

    pucReturn = pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) );

    TEST_ASSERT_EQUAL_PTR( pucBefore, pucReturn );
    TEST_ASSERT_EQUAL( 0, ( ( size_t ) pucReturn ) & portBYTE_ALIGNMENT_MASK );
    TEST_ASSERT_EQUAL( xFreeBytes - xBlockSize, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucReturn, heapUTEST_ALLOCATION_SIZE, 0x20 );
    vHeapTestAssertFilled( pucAfter, heapUTEST_ALLOCATION_SIZE, 0x30 );

    /* The free space after pucGuard is still in the free list. */
    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief Moving into the preceding free block returns any excess.
 */
void test_pvPortRealloc_GrowIntoPrecedingBlockSplitsExcess( void )
{
    const size_t xNewBlockSize = ( 2 * xBlockSize ) - heapUTEST_MINIMUM_BLOCK_SIZE - portBYTE_ALIGNMENT;
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBefore );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes - ( xNewBlockSize - xBlockSize ), xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBefore, heapUTEST_ALLOCATION_SIZE, 0x20 );
    TEST_ASSERT_EQUAL_PTR( pucBefore + xNewBlockSize, pvPortMalloc( 1 ) );
}

/**
 * @brief Growth that needs both neighboring free blocks merges all three.
 */
void test_pvPortRealloc_GrowIntoBothNeighbors( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBefore );
    vPortFree( pucAfter );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 3 * xBlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes - ( 2 * xBlockSize ), xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBefore, heapUTEST_ALLOCATION_SIZE, 0x20 );
    vHeapTestAssertFilled( pucGuard, heapUTEST_ALLOCATION_SIZE, 0x40 );

    /* Neither neighbor is left in the free list. */
    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief Growth with no free neighbors moves the block to a new allocation
 * and frees the old one.
 */
void test_pvPortRealloc_GrowMovesBlock( void )
{
    const size_t xNewBlockSize = heapUTEST_BLOCK_SIZE( 2 * heapUTEST_ALLOCATION_SIZE );
    size_t xFreeBytes;
    uint8_t * pucReturn;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    pucReturn = pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE );

    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pucReturn );
    vHeapTestAssertFilled( pucReturn, heapUTEST_ALLOCATION_SIZE, 0x20 );
    TEST_ASSERT_EQUAL( xFreeBytes - ( xNewBlockSize - xBlockSize ), xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief Free blocks that are not next to the block are not merged.
 */
void test_pvPortRealloc_GrowIgnoresFreeBlocksNotAdjacent( void )
{
    uint8_t * pucLow;
    uint8_t * pucFirst;
    uint8_t * pucSecond;

    pucLow = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    prvAllocateBlocks();
    vPortFree( pucLow );

    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE ) );

    /* pucLow and the old pucBlock are now free blocks of the same size, in
     * either order. */
    pucFirst = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucSecond = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    TEST_ASSERT_TRUE( ( ( pucFirst == pucLow ) && ( pucSecond == pucBlock ) ) ||
                      ( ( pucFirst == pucBlock ) && ( pucSecond == pucLow ) ) );
}

/**
 * @brief The free list is ordered by size, so the neighboring free blocks
 * can be anywhere in it, in either order.  Merging them must leave other free
 * blocks linked.
 */
void test_pvPortRealloc_GrowIntoNeighborsAnywhereInFreeList( void )
{
    const size_t xLargeBlockSize = heapUTEST_BLOCK_SIZE( 3 * heapUTEST_ALLOCATION_SIZE );
    uint8_t * pucLarge;
    uint8_t * pucOther;
    size_t xFreeBytes;

    pucBefore = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucBlock = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucLarge = pvPortMalloc( 3 * heapUTEST_ALLOCATION_SIZE );
    pucGuard = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucOther = pvPortMalloc( 2 * heapUTEST_ALLOCATION_SIZE );
    TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL_PTR( pucBefore + xBlockSize, pucBlock );
    TEST_ASSERT_EQUAL_PTR( pucBlock + xBlockSize, pucLarge );
    vHeapTestFill( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );

    /* Once freed, the list holds pucBefore, pucOther then pucLarge, and only
     * the first and last of those are next to pucBlock. */
    vPortFree( pucOther );
    vPortFree( pucLarge );
    vPortFree( pucBefore );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( xLargeBlockSize + ( 2 * xBlockSize ) ) ) );
    vHeapTestAssertFilled( pucBefore, heapUTEST_ALLOCATION_SIZE, 0x20 );
    TEST_ASSERT_EQUAL( xFreeBytes - xLargeBlockSize - xBlockSize, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucOther, pvPortMalloc( 2 * heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief If the block cannot grow and there is no room to move it, NULL is
 * returned and the block is left unchanged.
 */
void test_pvPortRealloc_FailureLeavesBlockUnchanged( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    prvExhaustHeap();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );

    /* The block is still allocated, with its original size. */
    vPortFree( pucBlock );
    TEST_ASSERT_EQUAL( xFreeBytes + xBlockSize, xPortGetFreeHeapSize() );
}

/**
 * @brief Sizes that overflow or that set the allocated bit fail, leaving the
 * block unchanged.
 */
void test_pvPortRealloc_InvalidSizeLeavesBlockUnchanged( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, SIZE_MAX ) );
    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, SIZE_MAX - heapUTEST_HEADER_SIZE ) );
    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, ( SIZE_MAX >> 1 ) + 1 ) );
    TEST_ASSERT_EQUAL( 3, xMallocFailedHookCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
}

/**
 * @brief Passing a block that is not allocated asserts and returns NULL
 * without changing the heap.
 */
void test_pvPortRealloc_FreedBlockAsserts( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBlock );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL( 0, xMallocFailedHookCount );

    xAssertionFailedCount = 0;
}

/**
 * @brief A pointer whose header is not that of an allocated block asserts
 * and returns NULL without changing the heap.
 */
void test_pvPortRealloc_CorruptHeaderAsserts( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortRealloc( pvHeapTestCorruptBlock(), 2 * heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );

    xAssertionFailedCount = 0;
}

/**
 * @brief A resize in place is traced as freeing the old block followed by
 * allocating the new one.
 */
void test_pvPortRealloc_TracesInPlaceResize( void )
{
    prvAllocateBlocks();
    vPortFree( pucBefore );
    vHeapTestResetTrace();

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) ) );

    TEST_ASSERT_EQUAL( 2, xHeapTraceEventCount );
    TEST_ASSERT_EQUAL( eHeapTraceFree, xHeapTraceEvents[ 0 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucBlock, xHeapTraceEvents[ 0 ].pvAddress );
    TEST_ASSERT_EQUAL( xBlockSize, xHeapTraceEvents[ 0 ].xSize );
    TEST_ASSERT_EQUAL( eHeapTraceMalloc, xHeapTraceEvents[ 1 ].eType );
    TEST_ASSERT_EQUAL_PTR( pucBefore, xHeapTraceEvents[ 1 ].pvAddress );
    TEST_ASSERT_EQUAL( 2 * xBlockSize, xHeapTraceEvents[ 1 ].xSize );
}
