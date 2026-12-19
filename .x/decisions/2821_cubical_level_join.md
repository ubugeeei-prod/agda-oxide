# 2821. Retry a universe join after comparing the carrier

The [explicit family comparison](2397_explicit_family.md) stalled
when its universe was the join of two open levels. The first comparison
had no unique way to split the join. The later carrier contains both
levels separately, but the trial stopped before comparing it.

In a lossy call trial, let a single direct unguarded equation on a
join of two flexible, unshifted levels wait for the other arguments.
Retry it once after progress. An unresolved equation or a mismatched
image still rolls back the trial. Do not assign either component from
the join itself.

Agda 2.8.0 and all four evaluators accepted the reduced example and
explicit levels. All rejected a wrong family index and swapped levels. See the
[control](../bench/history/2026_12_20_cubical_level_join/README.md).
