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

/*! @file heap_5_utest.c */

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
 * @brief Four adjacent blocks laid out at the start of the first region by
 * prvAllocateBlocks().  The tests
 * resize pucBlock, freeing pucBefore and pucAfter to make free neighbors.
 * pucGuard keeps pucAfter from merging with the free space that follows.
 */
static uint8_t * pucBefore;
static uint8_t * pucBlock;
static uint8_t * pucAfter;
static uint8_t * pucGuard;

/**
 * @brief Size of each of the blocks above.
 */
static const size_t xBlockSize = heapUTEST_BLOCK_SIZE( heapUTEST_ALLOCATION_SIZE );

/**
 * @brief Sizes of the two heap regions.  They are adjacent, so the only thing
 * separating them is the first region's end marker.
 */
#define heapUTEST_REGION_1_SIZE    ( ( size_t ) 1024 )
#define heapUTEST_REGION_2_SIZE    ( ( size_t ) 2048 )

/**
 * @brief Memory for both heap regions.
 */
static uint8_t ucHeapMemory[ heapUTEST_REGION_1_SIZE + heapUTEST_REGION_2_SIZE ] __attribute__( ( aligned( portBYTE_ALIGNMENT ) ) );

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

/* Allocate all of the remaining free space. */
static void prvExhaustHeap( void )
{
    HeapStats_t xStats;

    vPortGetHeapStats( &xStats );

    while( xStats.xSizeOfLargestFreeBlockInBytes > heapUTEST_MINIMUM_BLOCK_SIZE )
    {
        TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_REQUEST_SIZE( xStats.xSizeOfLargestFreeBlockInBytes ) ) );
        vPortGetHeapStats( &xStats );
    }
}

/* Define the two adjacent regions used by most tests. */
static void prvDefineHeapRegions( void )
{
    const HeapRegion_t xHeapRegions[] =
    {
        { ucHeapMemory,                           heapUTEST_REGION_1_SIZE },
        { ucHeapMemory + heapUTEST_REGION_1_SIZE, heapUTEST_REGION_2_SIZE },
        { NULL,                                   0                       }
    };

    vPortDefineHeapRegions( xHeapRegions );
}

/* =========================  CALLBACK FUNCTIONS  ========================== */

void vApplicationGetRandomHeapCanary( portPOINTER_SIZE_TYPE * pxHeapCanary )
{
    *pxHeapCanary = ( portPOINTER_SIZE_TYPE ) 0x5A5AA5A5U;
}

/* ===========================  UNITY FIXTURES  ============================ */

void setUp( void )
{
    vHeapTestSetUp();
    prvDefineHeapRegions();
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
 * @brief A request larger than any region fails, and one that uses all of a
 * region succeeds.
 */
void test_pvPortMalloc_FailsWhenTooLarge( void )
{
    const size_t xRegion2BlockSize = heapUTEST_REGION_2_SIZE - heapUTEST_HEADER_SIZE;
    size_t xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_NULL( pvPortMalloc( xRegion2BlockSize ) );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );
    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );

    TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_REQUEST_SIZE( xRegion2BlockSize ) ) );
    TEST_ASSERT_EQUAL( xFreeBytes - xRegion2BlockSize, xPortGetFreeHeapSize() );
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
 * @brief The free block at the lowest address that is large enough is used,
 * and the excess is split off.
 */
void test_pvPortMalloc_UsesFirstBlockLargeEnough( void )
{
    prvAllocateBlocks();
    vPortFree( pucBefore );
    vPortFree( pucAfter );

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortMalloc( 1 ) );
    TEST_ASSERT_EQUAL_PTR( pucBefore + heapUTEST_BLOCK_SIZE( 1 ), pvPortMalloc( 1 ) );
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
 * @brief The minimum ever free size follows the free size down, and can be
 * reset to it.
 */
void test_pvPortMalloc_UpdatesMinimumEverFreeSize( void )
{
    size_t xMinimum;

    prvAllocateBlocks();
    xMinimum = xPortGetFreeHeapSize();
    TEST_ASSERT_EQUAL( xMinimum, xPortGetMinimumEverFreeHeapSize() );

    /* Freeing, then allocating less than was freed, leaves it alone. */
    vPortFree( pucBlock );
    TEST_ASSERT_NOT_NULL( pvPortMalloc( 1 ) );
    TEST_ASSERT_EQUAL( xMinimum, xPortGetMinimumEverFreeHeapSize() );

    xPortResetHeapMinimumEverFreeHeapSize();
    TEST_ASSERT_EQUAL( xPortGetFreeHeapSize(), xPortGetMinimumEverFreeHeapSize() );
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
 * @brief A freed block is merged with free blocks on either side.
 */
void test_vPortFree_MergesWithNeighbors( void )
{
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucBefore );
    vPortFree( pucAfter );
    xFreeBytes = xPortGetFreeHeapSize();

    vPortFree( pucBlock );

    TEST_ASSERT_EQUAL( xFreeBytes + xBlockSize, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortMalloc( heapUTEST_REQUEST_SIZE( 3 * xBlockSize ) ) );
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
    TEST_ASSERT_NULL( pvPortCalloc( 1, heapUTEST_REGION_2_SIZE ) );
    TEST_ASSERT_NULL( pvPortCalloc( 0, 1 ) );
    TEST_ASSERT_EQUAL( 2, xMallocFailedHookCount );
}

/* ==========================  Heap information  =========================== */

/**
 * @brief vPortGetHeapStats() describes the free blocks and counts the
 * allocations and frees made.
 */
void test_vPortGetHeapStats_DescribesHeap( void )
{
    HeapStats_t xStats;

    prvAllocateBlocks();
    vPortFree( pucBefore );

    vPortGetHeapStats( &xStats );

    TEST_ASSERT_EQUAL( xPortGetFreeHeapSize(), xStats.xAvailableHeapSpaceInBytes );
    TEST_ASSERT_EQUAL( heapUTEST_REGION_2_SIZE - heapUTEST_HEADER_SIZE, xStats.xSizeOfLargestFreeBlockInBytes );
    TEST_ASSERT_EQUAL( xBlockSize, xStats.xSizeOfSmallestFreeBlockInBytes );

    /* pucBefore, the rest of the first region, the first region's end marker
     * and the second region. */
    TEST_ASSERT_EQUAL( 4, xStats.xNumberOfFreeBlocks );
    TEST_ASSERT_EQUAL( xPortGetMinimumEverFreeHeapSize(), xStats.xMinimumEverFreeBytesRemaining );
    TEST_ASSERT_EQUAL( 4, xStats.xNumberOfSuccessfulAllocations );
    TEST_ASSERT_EQUAL( 1, xStats.xNumberOfSuccessfulFrees );
}

/**
 * @brief vPortHeapResetState() empties the heap, ready for its regions to
 * be defined again.
 */
void test_vPortHeapResetState_EmptiesHeap( void )
{
    size_t xFreeBytes = xPortGetFreeHeapSize();

    prvAllocateBlocks();

    vPortHeapResetState();
    TEST_ASSERT_EQUAL( 0, xPortGetFreeHeapSize() );
    prvDefineHeapRegions();

    TEST_ASSERT_EQUAL( xFreeBytes, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/* ============================  Heap regions  ============================= */

/**
 * @brief A region that does not start on an aligned address starts at the
 * next one, and is shortened to keep its end inside the region.
 */
void test_vPortDefineHeapRegions_AlignsRegion( void )
{
    /* The first region runs from 1 to heapUTEST_REGION_1_SIZE - 7, neither of
     * which is aligned. */
    const HeapRegion_t xHeapRegions[] =
    {
        { ucHeapMemory + 1,                       heapUTEST_REGION_1_SIZE - 8 },
        { ucHeapMemory + heapUTEST_REGION_1_SIZE, heapUTEST_REGION_2_SIZE     },
        { NULL,                                   0                           }
    };
    const size_t xRegion1End = ( heapUTEST_REGION_1_SIZE - 7 - heapUTEST_HEADER_SIZE ) & ~( ( size_t ) portBYTE_ALIGNMENT_MASK );

    vPortHeapResetState();
    vPortDefineHeapRegions( xHeapRegions );

    TEST_ASSERT_EQUAL( ( xRegion1End - portBYTE_ALIGNMENT ) + ( heapUTEST_REGION_2_SIZE - heapUTEST_HEADER_SIZE ),
                       xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + portBYTE_ALIGNMENT + heapUTEST_HEADER_SIZE, pvPortMalloc( 1 ) );
}

/**
 * @brief Defining the regions a second time asserts.
 */
void test_vPortDefineHeapRegions_SecondCallAsserts( void )
{
    prvDefineHeapRegions();

    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );

    xAssertionFailedCount = 0;
}

/**
 * @brief Regions that are not in address order assert.
 */
void test_vPortDefineHeapRegions_RegionsOutOfOrderAssert( void )
{
    const HeapRegion_t xHeapRegions[] =
    {
        { ucHeapMemory + heapUTEST_REGION_1_SIZE, heapUTEST_REGION_2_SIZE },
        { ucHeapMemory,                           heapUTEST_REGION_1_SIZE },
        { NULL,                                   0                       }
    };

    vPortHeapResetState();
    vPortDefineHeapRegions( xHeapRegions );

    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );

    xAssertionFailedCount = 0;
}

/**
 * @brief Defining no regions asserts.
 */
void test_vPortDefineHeapRegions_NoRegionsAsserts( void )
{
    const HeapRegion_t xHeapRegions[] =
    {
        { NULL, 0 }
    };

    vPortHeapResetState();
    vPortDefineHeapRegions( xHeapRegions );

    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( 0, xPortGetFreeHeapSize() );

    xAssertionFailedCount = 0;
}

/**
 * @brief Allocating before the regions are defined asserts and fails.
 */
void test_pvPortMalloc_BeforeRegionsDefinedAsserts( void )
{
    vPortHeapResetState();

    TEST_ASSERT_NULL( pvPortMalloc( 1 ) );
    TEST_ASSERT_GREATER_THAN( 0, xAssertionFailedCount );
    TEST_ASSERT_EQUAL( 1, xMallocFailedHookCount );

    xAssertionFailedCount = 0;
}

/**
 * @brief Once the first region is full, allocations come from the next.
 */
void test_pvPortMalloc_UsesNextRegionWhenFull( void )
{
    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + heapUTEST_HEADER_SIZE,
                           pvPortMalloc( heapUTEST_REQUEST_SIZE( heapUTEST_REGION_1_SIZE - heapUTEST_HEADER_SIZE ) ) );
    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + heapUTEST_REGION_1_SIZE + heapUTEST_HEADER_SIZE, pvPortMalloc( 1 ) );
}

/**
 * @brief A block freed at the end of the last region is not merged with the
 * end marker, and can be allocated again.
 */
void test_vPortFree_BlockAtEndOfLastRegion( void )
{
    const size_t xRegion2BlockSize = heapUTEST_REGION_2_SIZE - heapUTEST_HEADER_SIZE;
    uint8_t * pucLast;

    TEST_ASSERT_NOT_NULL( pvPortMalloc( heapUTEST_REQUEST_SIZE( heapUTEST_REGION_1_SIZE - heapUTEST_HEADER_SIZE ) ) );
    pucLast = pvPortMalloc( heapUTEST_REQUEST_SIZE( xRegion2BlockSize ) );
    TEST_ASSERT_NOT_NULL( pucLast );
    TEST_ASSERT_EQUAL( 0, xPortGetFreeHeapSize() );

    vPortFree( pucLast );

    TEST_ASSERT_EQUAL( xRegion2BlockSize, xPortGetFreeHeapSize() );
    TEST_ASSERT_EQUAL_PTR( pucLast, pvPortMalloc( heapUTEST_REQUEST_SIZE( xRegion2BlockSize ) ) );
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

/* ===========================  pvPortRealloc()  =========================== */

/**
 * @brief A NULL pointer is allocated as pvPortMalloc() would.
 */
void test_pvPortRealloc_NullPointerAllocates( void )
{
    size_t xFreeBytes = xPortGetFreeHeapSize();
    uint8_t * pucReturn;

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
 * @brief Excess split off when shrinking is merged with a following free
 * block.
 */
void test_pvPortRealloc_ShrinkMergesExcessWithFollowingBlock( void )
{
    HeapStats_t xStatsBefore, xStatsAfter;

    prvAllocateBlocks();
    vPortFree( pucAfter );
    vPortGetHeapStats( &xStatsBefore );

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, 1 ) );

    vPortGetHeapStats( &xStatsAfter );
    TEST_ASSERT_EQUAL( xStatsBefore.xNumberOfFreeBlocks, xStatsAfter.xNumberOfFreeBlocks );
    TEST_ASSERT_EQUAL( xStatsBefore.xAvailableHeapSpaceInBytes + xBlockSize - heapUTEST_BLOCK_SIZE( 1 ),
                       xStatsAfter.xAvailableHeapSpaceInBytes );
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
    const size_t xNewBlockSize = heapUTEST_BLOCK_SIZE( 3 * heapUTEST_ALLOCATION_SIZE );
    size_t xFreeBytes;

    prvAllocateBlocks();
    vPortFree( pucAfter );
    vPortFree( pucGuard );
    xFreeBytes = xPortGetFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, 3 * heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL( xFreeBytes - ( xNewBlockSize - xBlockSize ), xPortGetFreeHeapSize() );
    vHeapTestAssertFilled( pucBlock, heapUTEST_ALLOCATION_SIZE, 0x20 );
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
    HeapStats_t xStatsBefore, xStatsAfter;
    uint8_t * pucReturn;

    prvAllocateBlocks();
    vPortGetHeapStats( &xStatsBefore );

    pucReturn = pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE );

    vPortGetHeapStats( &xStatsAfter );
    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pucReturn );
    vHeapTestAssertFilled( pucReturn, heapUTEST_ALLOCATION_SIZE, 0x20 );
    TEST_ASSERT_EQUAL( xStatsBefore.xAvailableHeapSpaceInBytes - ( xNewBlockSize - xBlockSize ),
                       xStatsAfter.xAvailableHeapSpaceInBytes );
    TEST_ASSERT_EQUAL( xStatsBefore.xNumberOfSuccessfulAllocations + 1, xStatsAfter.xNumberOfSuccessfulAllocations );
    TEST_ASSERT_EQUAL( xStatsBefore.xNumberOfSuccessfulFrees + 1, xStatsAfter.xNumberOfSuccessfulFrees );
    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}

/**
 * @brief Free blocks that are not next to the block are not merged.
 */
void test_pvPortRealloc_GrowIgnoresFreeBlocksNotAdjacent( void )
{
    uint8_t * pucLow;

    pucLow = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    prvAllocateBlocks();
    vPortFree( pucLow );

    TEST_ASSERT_EQUAL_PTR( pucGuard + xBlockSize, pvPortRealloc( pucBlock, 2 * heapUTEST_ALLOCATION_SIZE ) );
    TEST_ASSERT_EQUAL_PTR( pucLow, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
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
 * @brief Resizing in place does not count as a call to pvPortMalloc() or
 * vPortFree() in the heap statistics.
 */
void test_pvPortRealloc_InPlaceDoesNotChangeCallCounts( void )
{
    HeapStats_t xStatsBefore, xStatsAfter;

    prvAllocateBlocks();
    vPortFree( pucBefore );
    vPortFree( pucAfter );
    vPortGetHeapStats( &xStatsBefore );

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) ) );
    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, 1 ) );
    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 3 * xBlockSize ) ) );

    vPortGetHeapStats( &xStatsAfter );
    TEST_ASSERT_EQUAL( xStatsBefore.xNumberOfSuccessfulAllocations, xStatsAfter.xNumberOfSuccessfulAllocations );
    TEST_ASSERT_EQUAL( xStatsBefore.xNumberOfSuccessfulFrees, xStatsAfter.xNumberOfSuccessfulFrees );
}

/**
 * @brief Growing in place updates the minimum ever free heap size.
 */
void test_pvPortRealloc_UpdatesMinimumEverFreeSize( void )
{
    prvAllocateBlocks();
    vPortFree( pucAfter );
    xPortResetHeapMinimumEverFreeHeapSize();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( 2 * xBlockSize ) ) );
    TEST_ASSERT_EQUAL( xPortGetFreeHeapSize(), xPortGetMinimumEverFreeHeapSize() );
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

/**
 * @brief Excess split off when shrinking is cleared.
 */
void test_pvPortRealloc_ClearsExcessAfterShrink( void )
{
    const size_t xNewBlockSize = heapUTEST_BLOCK_SIZE( 1 );
    const uint8_t * pucByte;

    prvAllocateBlocks();

    TEST_ASSERT_EQUAL_PTR( pucBlock, pvPortRealloc( pucBlock, 1 ) );

    /* Everything after the excess's own header. */
    for( pucByte = pucBlock + xNewBlockSize; pucByte < ( pucBlock + xBlockSize - heapUTEST_HEADER_SIZE ); pucByte++ )
    {
        TEST_ASSERT_EQUAL_HEX8( 0, *pucByte );
    }
}

/**
 * @brief Excess split off after moving into the preceding free block is
 * cleared, including the part that held the old contents.
 */
void test_pvPortRealloc_ClearsExcessAfterMove( void )
{
    const size_t xNewBlockSize = ( 2 * xBlockSize ) - heapUTEST_MINIMUM_BLOCK_SIZE - portBYTE_ALIGNMENT;
    const uint8_t * pucByte;

    prvAllocateBlocks();
    vPortFree( pucBefore );

    TEST_ASSERT_EQUAL_PTR( pucBefore, pvPortRealloc( pucBlock, heapUTEST_REQUEST_SIZE( xNewBlockSize ) ) );

    for( pucByte = pucBefore + xNewBlockSize; pucByte < ( pucBefore + ( 2 * xBlockSize ) - heapUTEST_HEADER_SIZE ); pucByte++ )
    {
        TEST_ASSERT_EQUAL_HEX8( 0, *pucByte );
    }
}

/**
 * @brief A block at the end of a region is followed in the free list by the
 * region's zero sized end marker.  Growing it into the preceding free block
 * must leave both regions intact.
 */
void test_pvPortRealloc_GrowLastBlockInRegionIntoPrecedingBlock( void )
{
    const size_t xLastBlockSize = heapUTEST_REGION_1_SIZE - heapUTEST_HEADER_SIZE - xBlockSize;
    uint8_t * pucFirst;
    uint8_t * pucLast;

    /* Fill the first region with two blocks. */
    pucFirst = pvPortMalloc( heapUTEST_ALLOCATION_SIZE );
    pucLast = pvPortMalloc( heapUTEST_REQUEST_SIZE( xLastBlockSize ) );
    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + heapUTEST_HEADER_SIZE, pucFirst );
    TEST_ASSERT_EQUAL_PTR( pucFirst + xBlockSize, pucLast );
    vHeapTestFill( pucLast, heapUTEST_REQUEST_SIZE( xLastBlockSize ), 0x50 );
    vPortFree( pucFirst );

    TEST_ASSERT_EQUAL_PTR( pucFirst, pvPortRealloc( pucLast, heapUTEST_REQUEST_SIZE( xBlockSize + xLastBlockSize ) ) );
    vHeapTestAssertFilled( pucFirst, heapUTEST_REQUEST_SIZE( xLastBlockSize ), 0x50 );
    TEST_ASSERT_EQUAL( heapUTEST_REGION_2_SIZE - heapUTEST_HEADER_SIZE, xPortGetFreeHeapSize() );

    /* The second region can still be allocated from, and once freed the
     * first region is again a single block. */
    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + heapUTEST_REGION_1_SIZE + heapUTEST_HEADER_SIZE,
                           pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
    vPortFree( pucFirst );
    TEST_ASSERT_EQUAL_PTR( pucFirst, pvPortMalloc( heapUTEST_REQUEST_SIZE( heapUTEST_REGION_1_SIZE - heapUTEST_HEADER_SIZE ) ) );
}

/**
 * @brief A block that fills its region is never merged with free space in
 * the next region, even when the regions are adjacent, so growing it moves
 * it into the next region.
 */
void test_pvPortRealloc_MovesBetweenRegions( void )
{
    const size_t xFirstBlockSize = heapUTEST_REGION_1_SIZE - heapUTEST_HEADER_SIZE;
    uint8_t * pucFirst;
    uint8_t * pucReturn;

    pucFirst = pvPortMalloc( heapUTEST_REQUEST_SIZE( xFirstBlockSize ) );
    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + heapUTEST_HEADER_SIZE, pucFirst );
    vHeapTestFill( pucFirst, heapUTEST_REQUEST_SIZE( xFirstBlockSize ), 0x60 );

    pucReturn = pvPortRealloc( pucFirst, heapUTEST_REQUEST_SIZE( xFirstBlockSize + xBlockSize ) );

    TEST_ASSERT_EQUAL_PTR( ucHeapMemory + heapUTEST_REGION_1_SIZE + heapUTEST_HEADER_SIZE, pucReturn );
    vHeapTestAssertFilled( pucReturn, heapUTEST_REQUEST_SIZE( xFirstBlockSize ), 0x60 );
    TEST_ASSERT_EQUAL_PTR( pucFirst, pvPortMalloc( heapUTEST_ALLOCATION_SIZE ) );
}
