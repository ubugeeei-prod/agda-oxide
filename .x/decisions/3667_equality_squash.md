# Check Squash in Equality

The embedding proof at 329:9 compares a dependent pair whose
parameters mention two elements of the same singleton. It now uses
[typed comparison under binders](3657_singleton_function_parameters.md)
and [map inference](3663_inferred_maps_at_singletons.md). Both the
input and the inferred map are checked.

Agda 2.8.0 accepted the pinned module. All four release modes agreed
on 3,564 definitions with the default limits. Squash.Erased-matches
still fails on a separate comparison at 33:20. Can a withheld map
and a variable be compared at their common singleton type?

See the [replay and cumulative inventory](../bench/history/2026_12_23_equality_squash/README.md).
