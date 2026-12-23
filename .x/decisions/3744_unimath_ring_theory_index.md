# Check the ring-theory index in agda-unimath

The pinned ring-theory module publicly imports 101 distinct
modules. All 101 were already in the cumulative ledger. Check the
index directly to cover their combined scope. Its output reports zero
local definitions because the file only re-exports imports. Count one
additional path and leave the imported paths unchanged.

Release 056ca4fdf produced identical results in the four evaluation
modes under the default limits. In a separate export of the pinned
sources, Agda 2.8.0 used the project library and previously built
dependency interfaces with the index interface removed. It exited 0
in 73.67 seconds, with 30.83 seconds of user CPU and a peak RSS of
2,060,009,472 bytes. The cumulative total still spans multiple builds.

See the [replay and cumulative inventory](../bench/history/2026_12_23_unimath_ring_theory_index/README.md).
