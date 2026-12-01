# indent with spaces
.RECIPEPREFIX := $(.RECIPEPREFIX) $(.RECIPEPREFIX)

# Do not move this line below the include
MAKEFILE_ABSPATH    :=  $(abspath $(lastword $(MAKEFILE_LIST)))
include ../../makefile.in
include ../smp.in

# PROJECT_SRC lists the .c files under test
PROJECT_SRC         :=  tasks.c queue.c stream_buffer.c event_groups.c timers.c

# PROJECT_DEPS_SRC list the .c file that are dependencies of PROJECT_SRC files
# Files in PROJECT_DEPS_SRC are excluded from coverage measurements
PROJECT_DEPS_SRC    := list.c

# PROJECT_HEADER_DEPS: headers that should be excluded from coverage measurements.
PROJECT_HEADER_DEPS :=  FreeRTOS.h

# SUITE_UT_SRC: .c files that contain test cases (must end in _utest.c)
SUITE_UT_SRC        :=  granular_lock_tasks_utest.c \
                        granular_lock_timers_utest.c \
                        granular_lock_queue_utest.c \
                        granular_lock_stream_buffer_utest.c \
                        granular_lock_event_groups_utest.c \
                        covg_granular_lock_tasks_utest.c \
                        granular_lock_deferred_utest.c \
                        granular_lock_preemption_utest.c \
                        covg_granular_lock_runstate_utest.c \
                        granular_lock_queue_api_utest.c \
                        granular_lock_misc_utest.c \
                        granular_lock_lock_order_utest.c \
                        granular_lock_timer_wait_utest.c \
                        granular_lock_isr_lock_rule_utest.c

# SUITE_SUPPORT_SRC: .c files used for testing that do not contain test cases.
# Paths are relative to PROJECT_DIR
SUITE_SUPPORT_SRC   := smp_utest_common.c
SUITE_SUPPORT_SRC   += granular_lock_utest_common.c

# List the headers used by PROJECT_SRC that you would like to mock
MOCK_FILES_FP   +=  $(KERNEL_DIR)/include/timers.h
MOCK_FILES_FP   +=  $(UT_ROOT_DIR)/config/fake_assert.h
MOCK_FILES_FP   +=  $(UT_ROOT_DIR)/config/fake_port.h
MOCK_FILES_FP   +=  $(UT_ROOT_DIR)/smp/granular_lock/portmacro.h

# List any addiitonal flags needed by the preprocessor
CPPFLAGS            +=

# List any addiitonal flags needed by the compiler
CFLAGS              +=

# Try not to edit beyond this line unless necessary.

# Project is determined based on path: $(UT_ROOT_DIR)/$(PROJECT)
PROJECT         :=  $(lastword $(subst /, ,$(dir $(abspath $(MAKEFILE_ABSPATH)/../))))
SUITE           :=  $(lastword $(subst /, ,$(dir $(MAKEFILE_ABSPATH))))

# Make variables available to included makefile
export

include ../../testdir.mk


