# Keep proof fields out of projected equality splits

[Decision 1405](1405_projected_equalities.md) exposed both components
of a pair before matching projected equalities. In
[the Prop field example](../fixtures/owned/features/ch31_prop/ex06_prop_fields.agda),
the other component is proof irrelevant. CI caught an extra split on
`Fin` before the match on `refl` in the
[existing HIR snapshot](../fixtures/.snap/semantic/ch31_prop/ex06_prop_fields.snap).

Require both fields to be relevant before choosing the pair split.
Leave a record with an irrelevant sibling to ordinary index refinement.
The resulting HIR matches the earlier dump byte for byte. The 74 index
tests, 45 clause tests and coverage differential pass, as do all 75
definitions in the original monoidal relations instance. The snapshot
stays unchanged. Whether to extend the split to larger relevant records
remains open.
