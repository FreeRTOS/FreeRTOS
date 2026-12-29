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

/*! @file heap_utest_common.h */

#ifndef HEAP_UTEST_COMMON_H
#define HEAP_UTEST_COMMON_H

#include <stddef.h>
#include <stdint.h>

#include "FreeRTOS.h"

/**
 * @brief Size of the BlockLink_t header heap_2, heap_4 and heap_5 place
 * before each block, calculated as those files calculate xHeapStructSize.
 */
#define heapUTEST_HEADER_SIZE                                           \
    ( ( sizeof( void * ) + sizeof( size_t ) + portBYTE_ALIGNMENT_MASK ) \
      & ~( ( size_t ) portBYTE_ALIGNMENT_MASK ) )

/**
 * @brief Size of the block, header included, that pvPortMalloc() uses for
 * a request of x bytes.
 */
#define heapUTEST_BLOCK_SIZE( x )                                 \
    ( ( ( x ) + heapUTEST_HEADER_SIZE + portBYTE_ALIGNMENT_MASK ) \
      & ~( ( size_t ) portBYTE_ALIGNMENT_MASK ) )

/**
 * @brief Request size that results in a block of exactly x bytes, where x
 * is a multiple of portBYTE_ALIGNMENT.
 */
#define heapUTEST_REQUEST_SIZE( x )    ( ( x ) - heapUTEST_HEADER_SIZE )

/**
 * @brief A block is only split if the excess is larger than this.
 */
#define heapUTEST_MINIMUM_BLOCK_SIZE    ( heapUTEST_HEADER_SIZE * 2U )

/**
 * @brief Request size of each of the blocks the tests lay out.
 */
#define heapUTEST_ALLOCATION_SIZE       ( ( size_t ) 100U )

/**
 * @brief Maximum number of trace events recorded between resets.
 */
#define heapUTEST_MAX_TRACE_EVENTS      ( 8U )

typedef enum
{
    eHeapTraceMalloc,
    eHeapTraceFree
} HeapTraceType_t;

typedef struct
{
    HeapTraceType_t eType;
    void * pvAddress;
    size_t xSize;
} HeapTraceEvent_t;

/**
 * @brief Number of calls to vApplicationMallocFailedHook().
 */
extern size_t xMallocFailedHookCount;

/**
 * @brief Number of failed configASSERT() checks.  tearDown fails the test if
 * this is not zero, so tests that expect an assertion must clear it.
 */
extern size_t xAssertionFailedCount;

/**
 * @brief traceMALLOC() and traceFREE() calls made since the last call to
 * vHeapTestResetTrace().  Only the first heapUTEST_MAX_TRACE_EVENTS are
 * recorded, but all are counted.
 */
extern HeapTraceEvent_t xHeapTraceEvents[ heapUTEST_MAX_TRACE_EVENTS ];
extern size_t xHeapTraceEventCount;

/**
 * @brief Reset the heap and the counters above, and set up the mocks.
 */
void vHeapTestSetUp( void );

/**
 * @brief Check every vTaskSuspendAll() was matched by xTaskResumeAll() and
 * that there were no unexpected assertions, then verify the mocks.
 */
void vHeapTestTearDown( void );

void vHeapTestResetTrace( void );

/**
 * @brief Whether vTaskSuspendAll() has been called more often than
 * xTaskResumeAll().
 */
BaseType_t xHeapTestSchedulerSuspended( void );

/**
 * @brief Return a pointer to a block outside the heap whose header marks it
 * as allocated but still links it into a list, as no valid block does.
 */
void * pvHeapTestCorruptBlock( void );

/**
 * @brief Fill a buffer with a pattern derived from ucSeed.
 */
void vHeapTestFill( void * pvBuffer,
                    size_t xLength,
                    uint8_t ucSeed );

/**
 * @brief Assert that a buffer still holds the pattern written by
 * vHeapTestFill().
 */
void vHeapTestAssertFilled( const void * pvBuffer,
                            size_t xLength,
                            uint8_t ucSeed );

#endif /* HEAP_UTEST_COMMON_H */
