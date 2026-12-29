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
