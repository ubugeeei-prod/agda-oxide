# 1553. Retain polymorphic with-expressions with function results

PS-Lenses' `Domain/QList.agda` abstracts over the result of
`mergeList` and a proof about that result. The proof has an implicit
result index which the branch supplies when applying the abstracted
proof. Instantiating that implicit at the with-expression creates a
metavariable before the branch can determine it.

Follow [Agda 2.8.0's
`inferExprForWith`](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Rules/Term.hs#L1614).
Inspect the result after opening the leading hidden binders with
rigid variables. Use ordinary implicit insertion when that result
is a datatype or record. Keep the original polymorphic expression
in other cases. The peek consumes the ordinary checker budget
and leaves the hidden argument inference to the selected rule.

The [auxiliary checks](../../agda-oxide/semantics/elab/expressions/auxiliary_test.ml)
cover a function used at two different hidden types in one branch,
a proof that needs a hidden index specific to its branch, and an
implicitly applied Boolean scrutinee. Agda 2.8.0 and all four Ag2O
evaluation modes agree on these cases and reject an omitted branch.

The [replay and measurements](../bench/history/2026_12_15_polymorphic_with_expressions/README.md)
record the next diagnostic in `QList` and the full PLFA replay.
