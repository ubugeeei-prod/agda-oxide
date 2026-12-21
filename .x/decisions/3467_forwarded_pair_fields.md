# 3467. Infer a transport witness from a forwarded pair field

UniMath's sign delooping needs the last endpoint of a nested
application of `ap` at line 401. Record eta exposes a field of
transport instead of the whole call. The projected selector rule
for two rigid alternatives cannot recover this argument.

In lossy inference consider a single saturated clause with one
nullary match on a datatype with just that constructor. Require
the clause to forward its final argument and observe the relevant
first field of a visible eta pair. Compare the rigid field without
solving, then try the ordinary clause inverse under its depth limit.
Require the blocker to resolve and recheck the original projected
equation. Retract the entire attempt on mismatch or delay. The
other field is still checked by ordinary eta comparison.

The [specification](../../agda-oxide/semantics/core/unify/unify_projected_calls.agda)
states the field equation for reflexivity. The executable tests cover
the inference boundary and rollback. Can we avoid materializing
large proofs while checking the enclosing termination group? See the
[measurements](../bench/history/2026_12_22_forwarded_pair_fields/README.md).
