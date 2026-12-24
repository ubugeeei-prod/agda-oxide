# Keep instance fields when a record module is copied

`module C = R` copies the projections of `R`, and a copy that has not been given
the record still projects from it. Agda keeps treating the instance fields among
them as candidates for a variable of the record type. agx dropped the mark on the
copy, so `Graded/Erasure/Consequences/Identity` and
`Graded/Erasure/Consequences/Resurrectable` of graded-type-theory found no
instance.

`register_copy` in
[`instances_candidates.ml`](../../agda-oxide/semantics/elab/constraints/instances_candidates.ml)
passes the mark on while the copy takes the record. A copy that has been given the
record is an ordinary instance, as before.

[Measurements](../bench/history/2026_12_25_graded_type_theory_roots/README.md).
