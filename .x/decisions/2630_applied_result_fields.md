# Prune unused applications of fields on rigid results

In Equality's `Nat/Eliminator.agda`, the equation for the omitted
argument to `trans` at line 128 mentions the eliminator on both sides.
Comparing heads alone keeps a dependency on a projected method call
even though its input contains a rigid variable absent from the result.

Route `(f y).field x` through the existing rigid occurrence check.
Keep arguments whose rigid variables are all present. Narrowing still
leaves the original equations to be checked. Applying this to arbitrary
projected methods also solved a nested sibling section that must remain
blocked. Restrict the rule to projections directly following application.
The regression exercises both a retained input and a successful retry.

All 355 unification and 149 elaboration cases passed, including the
sibling section rejection. Agda 2.8.0 checked the pinned module and all
four evaluators checked 658 definitions under the default limits.
The control used 131,072 more bytes at peak. Timing varied with concurrent
checks and the control spans intervening changes on main.

See the [control measurements](../bench/history/2026_12_19_applied_result_fields/README.md).
