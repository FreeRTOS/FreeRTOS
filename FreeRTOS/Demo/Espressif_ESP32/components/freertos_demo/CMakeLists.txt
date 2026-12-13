# freertos_demo: compiles the FreeRTOS Common/Minimal test sources as an
# ESP-IDF component.
set(COMMON_DIR "${CMAKE_CURRENT_LIST_DIR}/../../../Common")

set(COMMON_MINIMAL_SRCS
    "${COMMON_DIR}/Minimal/AbortDelay.c"
    "${COMMON_DIR}/Minimal/BlockQ.c"
    "${COMMON_DIR}/Minimal/blocktim.c"
    "${COMMON_DIR}/Minimal/countsem.c"
    "${COMMON_DIR}/Minimal/death.c"
    "${COMMON_DIR}/Minimal/dynamic.c"
    "${COMMON_DIR}/Minimal/EventGroupsDemo.c"
    "${COMMON_DIR}/Minimal/flop.c"
    "${COMMON_DIR}/Minimal/GenQTest.c"
    "${COMMON_DIR}/Minimal/integer.c"
    "${COMMON_DIR}/Minimal/IntQueue.c"
    "${COMMON_DIR}/Minimal/IntSemTest.c"
    "${COMMON_DIR}/Minimal/MessageBufferAMP.c"
    "${COMMON_DIR}/Minimal/MessageBufferDemo.c"
    "${COMMON_DIR}/Minimal/PollQ.c"
    "${COMMON_DIR}/Minimal/QPeek.c"
    "${COMMON_DIR}/Minimal/QueueOverwrite.c"
    "${COMMON_DIR}/Minimal/QueueSet.c"
    "${COMMON_DIR}/Minimal/QueueSetPolling.c"
    "${COMMON_DIR}/Minimal/recmutex.c"
    "${COMMON_DIR}/Minimal/semtest.c"
    "${COMMON_DIR}/Minimal/StaticAllocation.c"
    "${COMMON_DIR}/Minimal/StreamBufferDemo.c"
    "${COMMON_DIR}/Minimal/StreamBufferInterrupt.c"
    "${COMMON_DIR}/Minimal/TaskNotify.c"
    "${COMMON_DIR}/Minimal/TimerDemo.c"
)

idf_component_register(
    SRCS ${COMMON_MINIMAL_SRCS}
    INCLUDE_DIRS "${COMMON_DIR}/include" "${CMAKE_CURRENT_LIST_DIR}"
    PRIV_REQUIRES freertos
)

# These checks run after idf_component_register(), as the sdkconfig values are
# not loaded in the early requirements pass.  Common/Minimal calls
# portENTER_CRITICAL() without arguments, which only the SMP kernel provides.
if(NOT CONFIG_FREERTOS_SMP)
    message(FATAL_ERROR "The demo needs CONFIG_FREERTOS_SMP, which this ESP-IDF does not "
                        "enable for the target, see README.md.")
endif()

# The sweep configs select the scheduling model with
# CONFIG_FREERTOS_RUN_MULTIPLE_PRIORITIES, which only an ESP-IDF with the SMP
# kernel of FreeRTOS/FreeRTOS-Kernel#1154 provides.  Without it the single
# priority config would build as multiple priorities.  An option set to n is
# defined as an empty variable, so NOT DEFINED matches only a missing option.
if(NOT DEFINED CONFIG_FREERTOS_RUN_MULTIPLE_PRIORITIES)
    message(FATAL_ERROR "This ESP-IDF has no CONFIG_FREERTOS_RUN_MULTIPLE_PRIORITIES. "
                        "Build the demo with an ESP-IDF that holds the SMP kernel of "
                        "FreeRTOS/FreeRTOS-Kernel#1154, see README.md.")
endif()

# Common/Minimal includes kernel headers by bare name (#include "FreeRTOS.h")
# whereas ESP-IDF exposes them under a freertos/ prefix.  Add the kernel's
# include/freertos directory so the bare includes resolve.
idf_component_get_property(freertos_dir freertos COMPONENT_DIR)
target_include_directories(${COMPONENT_LIB} PRIVATE
    "${freertos_dir}/FreeRTOS-Kernel-SMP/include/freertos"
)

# StreamBufferDemo's prvInterruptTriggerLevelTest expects sub-tick-precise
# receiver wakeup; allow a small tolerance to absorb dispatch jitter.
target_compile_definitions(${COMPONENT_LIB} PRIVATE
    configSTREAM_BUFFER_TRIGGER_LEVEL_TEST_MARGIN=4
)
