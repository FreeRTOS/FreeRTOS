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

/*! @file FreeRTOSConfig.h */

#ifndef HEAP_UTEST_FREERTOS_CONFIG_H
#define HEAP_UTEST_FREERTOS_CONFIG_H

/* Start from the configuration shared by the other unit tests. */
#include "../../config/FreeRTOSConfig.h"

#include <stddef.h>

#undef configTOTAL_HEAP_SIZE
#define configTOTAL_HEAP_SIZE               ( ( size_t ) 4096 )

#define configSUPPORT_HEAP_REALLOC          1

/* heap_4.c and heap_5.c share most of their code, so heap_4 is tested with
 * the heap protector and memory clearing disabled, and heap_5 with them
 * enabled. */
#define configENABLE_HEAP_PROTECTOR         0
#define configHEAP_CLEAR_MEMORY_ON_FREE     0

/* The test provides ucHeap, so that it can make it unaligned. */
#define configAPPLICATION_ALLOCATED_HEAP    1

/* Record allocations and frees so the tests can check them. */
void vHeapTestTraceMalloc( void * pvAddress,
                           size_t xSize );
void vHeapTestTraceFree( void * pvAddress,
                         size_t xSize );

#define traceMALLOC( pvAddress, uiSize )    vHeapTestTraceMalloc( ( pvAddress ), ( size_t ) ( uiSize ) )
#define traceFREE( pvAddress, uiSize )      vHeapTestTraceFree( ( pvAddress ), ( size_t ) ( uiSize ) )

#endif /* HEAP_UTEST_FREERTOS_CONFIG_H */
