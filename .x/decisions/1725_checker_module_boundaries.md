# Separate checker requests and checked import caches

The request module owns source input, diagnostics, navigation, and the
transition from syntax to an elaboration result. The batch cache owns
serial and parallel import admission and publication. The editor cache
owns prefix reuse, invalidation, and eviction across editor requests.
Both invoke the same request engine. The public Check signature and
the cache admission and resource limits stay the same.

The checker, recovery, and LSP tests pass along with formatting and lint.
The original specification re-exports all three safe specification
modules, each checked by Agda 2.8.0 and all four Ag2O checking modes.
The largest source in the split is 579 lines.

The [paired import workload](../bench/history/2026_12_15_checker_modules/README.md)
preserves each of its 24 check results with one or two jobs. The interval
for the paired CPU-time change includes zero in each run mode.
