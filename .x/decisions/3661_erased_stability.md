# Check Erased.Stability in Equality

Count the pinned root after [constructor erasure](3658_record_constructor_quantities.md)
and [deferred pattern checking](3660_polymorphic_record_patterns.md).
The composition at 307:30 and the nested pattern at 380:108 both
check in context. All four modes completed 3,019 definitions with
identical output and the default resource limits. Agda 2.8.0 also
accepted the root.

Which importing modules finish within the same limits? Require a
separate invocation for each before recording it.

See the [replay and cumulative inventory](../bench/history/2026_12_23_erased_stability/README.md).
