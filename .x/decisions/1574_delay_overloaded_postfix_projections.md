# 1574. Delay overloaded postfix projections with an unknown receiver

The PS-Lenses constructor `≤dtc-RT` uses `r .A-req` before its
result determines that `r` has type `ReqC`. At that point both
`Req.A-req` and `ReqC.A-req` are visible. Immediate selection
cannot choose between them.

[Agda 2.8.0's projection
elaborator](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Rules/Application.hs#L1416)
keeps the checked principal argument and postpones selection until
its type is known. Reuse the elaboration obligation queue to do
this for postfix projections whose candidates are direct record fields
with relevant, non-erased declarations. Retain the receiver and its type
after inserting their hidden arguments once. Retry with the original erasure modes
and use the same selection and field checks as an immediate
projection. The obligation checks both the inferred field type and
the placeholder term before succeeding.

The [expression tests](../../agda-oxide/semantics/elab/expressions/expression_test.ml)
check later receiver types with different projected result types
and reject an unresolved receiver, a record with no matching field,
and an incompatible expected type. Pinned Agda agrees with the
positive and negative judgments.

The [replay and measurements](../bench/history/2026_12_15_delayed_postfix_projections/README.md)
record two modules restored by postponed projections and all 23
PS-Lenses modules with [1576](1576_with_clause_relevance.md) applied.
