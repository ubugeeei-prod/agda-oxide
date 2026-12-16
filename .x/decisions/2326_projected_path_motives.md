# 2326. Prune a missing field from a path motive

Cubical f92da774 Data.Int.Divisibility line 301 splits on
`qr .normIneq` with an inferred motive. After
[checking path clauses at the original index](2325_path_index.md), this
split was the first error. Its target must be fibrant. The result path
mentions `qr .rem`, so ordinary variable pruning keeps both the record
and its projection. This leaves a non-pattern equation of the form
`?B r (r .b) = PathP _ _ (r .rem) zero`.

During the existing retry of stuck equations, recognize a fully applied
builtin path and a final bare projection. Reuse the field occurrence
check on the entire quoted path. The record must support eta, have only
relevant fields and occur as a whole argument of the family. If the
projection is absent, restrict the family and retry the original equation.
The remaining record supplies the sibling field. Neither the split rules
nor the budget change. Inferring the sort from an outstanding obligation
alone left an unsolved motive in the reduced example.

The [kernel cases](../../agda-oxide/semantics/core/unify/unify_projection_pruning_test.ml)
check conversion after retry and preserve the equation if the endpoint
uses the field or the whole record, eta is off, a field is irrelevant or
the head is an unrelated axiom. The
[source case](../../agda-oxide/semantics/elab/clauses/definition_body_test.ml)
passes with Agda 2.8.0 and all four evaluator modes. Both reject a natural
in the second branch and a strict motive. Agda rejects the strict split
while ag2o reports the incompatible sorts `Set !=< SSet`.

[Measurements](../bench/history/2026_12_17_projected_path_motives/README.md)
include the original project file. Whether other type formers need the
same retry remains open.
