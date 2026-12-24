# Leave a constructor that a match fixed ambiguous

After a match fixes a field of a record in scope, an equation such as
`?m record = true` has two solutions: the constant `true`, and the field that the
match made `true`. agx chose the constant. In
`Graded/Erasure/LogicalRelation/Fundamental/Pi-Sigma` of graded-type-theory, the
other choice was the right one, and the module stopped at 148:68.

`refined_solution` in [`rename.ml`](../../agda-oxide/semantics/core/rename/rename.ml) now gives
no solution when the right side mentions a constructor that the match put into
the record. The equation waits, as in Agda, until another one decides.
[The specification](../../agda-oxide/semantics/core/rename/rename_refined.agda) proves that the
two solutions agree where the match holds and differ elsewhere.

[Measurements](../bench/history/2026_12_25_graded_type_theory_roots/README.md).
