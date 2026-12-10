# FreeRTOS Common/Minimal Demo on Espressif Targets

A port of the FreeRTOS `Common/Minimal` test bar to ESP-IDF.  A Check
task polls each demo task's `xAreXxxStillRunning()` probe on a fixed
cycle and reports per-test results in a Unity-style format.

## Requirements

The demo needs an ESP-IDF that builds the SMP kernel of
FreeRTOS/FreeRTOS-Kernel#1154 and has the option
`CONFIG_FREERTOS_RUN_MULTIPLE_PRIORITIES`.  ESP-IDF `master` has neither.  The
branch `feature/freertos_smp_granular_locks_v4` of
https://github.com/sudeep-mohanty/esp-idf has both:

```sh
git clone -b feature/freertos_smp_granular_locks_v4 --recursive https://github.com/sudeep-mohanty/esp-idf.git
```

With an ESP-IDF without the option the build stops with an error, so that the
single priority config is not built as multiple priorities.

## Quickstart

```sh
. $IDF_PATH/export.sh
idf.py set-target esp32 build flash monitor
```

Per-cycle output:

```
----- Cycle 2 (tick 6028) -----
test_MessageBuffer:PASS
test_TaskNotification:PASS
...
test_IntQueue:PASS
Cycle 2: 26 PASS  0 FAIL
```

After the configured run duration, a final summary is printed.  The default
config runs 26 checks per cycle, `sdkconfig.ci.smp_multi_prio` 19 (see
"Excluded tests"):

```
-----------------------
Demo run complete: 60 cycles, 180 s.

Per-test totals (PASS / FAIL over 60 cycles):
  test_MessageBuffer         60 /     0
  ...
  test_IntQueue              60 /     0

1560 Tests 0 Failures
OK
-----------------------
```

## Compile-time options

| Macro                  | Default | Effect                                          |
| ---------------------- | ------- | ----------------------------------------------- |
| `mainDEMO_DURATION_S`  | `180`   | Total runtime in seconds.  `0` runs unbounded.  |

Override with the `EXTRA_CFLAGS` environment variable, which ESP-IDF reads when
the project is configured, so a changed value needs a clean build:

```sh
EXTRA_CFLAGS="-DmainDEMO_DURATION_S=3600" idf.py fullclean build   # 1 hour
EXTRA_CFLAGS="-DmainDEMO_DURATION_S=0" idf.py fullclean build      # forever
```

## Config sweep

Three sweep configs, selected with `-DSDKCONFIG_DEFAULTS`:

```sh
idf.py -DSDKCONFIG_DEFAULTS="sdkconfig.defaults;sdkconfig.ci.smp_multi_prio" \
       set-target esp32 build
```

| Config                          | Coverage                                              |
| ------------------------------- | ----------------------------------------------------- |
| `sdkconfig.ci.smp_single_prio`  | Primary config.  Dual-core, single-priority.          |
| `sdkconfig.ci.smp_multi_prio`   | Dual-core, multi-priority scheduling.                 |
| `sdkconfig.ci.smp_unicore`      | Single-core mode.                                     |

`sdkconfig.defaults` already selects the primary config, so each sweep file
carries only the setting it changes.

The demo requires `CONFIG_FREERTOS_SMP=y`, and the build stops without it.
`Common/Minimal` calls `portENTER_CRITICAL()` with no arguments, which
ESP-IDF's non-SMP FreeRTOS does not provide.

## Multi-target support

The ESP-IDF branch named above enables `CONFIG_FREERTOS_SMP` on ESP32,
ESP32-S2, ESP32-S3, ESP32-S31, ESP32-P4, ESP32-C2, ESP32-C3, ESP32-C5,
ESP32-C6, ESP32-C61, ESP32-H2 and ESP32-H21.  The two core sweeps need a target
with two cores (ESP32, ESP32-S3, ESP32-S31, ESP32-P4).  The demo has been run
on ESP32, ESP32-S31 and ESP32-P4.  Select the target with
`idf.py set-target <target>`.  Settings for one target only go into
`sdkconfig.defaults.<target>`, as for `sdkconfig.defaults.esp32`.

## Excluded tests

Some `Common/Minimal` tests assume a higher priority task blocks a lower
priority one from running, which does not hold when
`configRUN_MULTIPLE_PRIORITIES` is 1 on more than one core.  Those tests are
not created in that configuration and simply do not appear in the output; see
`mainENABLE_ORDER_DEPENDENT_TESTS` in `main/main_full.c`.  The cycle totals
differ between sweeps for that reason.

## Pass criterion

The final summary line must end with `OK`.  Any `FAIL` in any cycle is
reported in the per-test totals and flips the verdict to `FAILED`.
