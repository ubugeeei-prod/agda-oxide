# 2192. Infer a path carrier after the dependent index

In Cubical Mini's Data.Unit.Base, the first argument of
`hlevel-basic-instance 0 (refl , λ _ → refl)` chooses contractibility.
Checking both reflexivity witnesses immediately leaves an equation
between endpoints without the unit type needed to compare them by eta.

Use the existing operand plan when the result is a defined record
whose final argument is a path and one explicit argument precedes
a hidden binder after the index. Check the index now. The ordinary
dependency check decides whether the proof can wait. Comparing the
target first then supplies the carrier of the independent proof.
Leave the equation solver, eta rules and proof obligations unchanged.

[Controls and measurements](../bench/history/2026_12_16_indexed_path_records/README.md)
include mismatched endpoints, an impossible index, a wrong witness
and an unresolved goal. A written trailing hidden argument can still
require the programmer to supply the carrier. Extending planning to
named arguments that skip hidden binders remains open.
