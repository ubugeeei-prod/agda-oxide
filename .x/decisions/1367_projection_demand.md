# Run demand calls in the projection mode too

[`1323_demanded_operands`](1323_demanded_operands.md) disabled demand calls
in the projection mode, because `Case_projection.reduce` handled
projection-like functions there. A call such as `if b then f x else f y`
therefore evaluated both arms in that mode. The `lib/agda` lane found
recursions through both arms that check in microseconds in the reference
mode and exhaust the budget in the projection mode.

## Decision

`demand_enabled` no longer depends on the evaluation mode. A demand call
walks its plan as in the other modes. Its fallback still goes through
`eval_application_from`. In the projection mode that does not take the
direct case entry, so it reaches `apply_definition`, which consults the
projection cache exactly as before. Only calls that finish inside the
demand walk bypass the cache, and they compute the same value. Operand
capture, call inference and active rewriting still disable deferral. The
unit test that evaluates `twice 60` within 1,000 steps now runs in all
four modes.

## Evidence

`walk 30` now checks in 50.9 M instructions in the projection mode. The
baseline exhausted the budget after 81.5 G. `Dup30` and the original LIS
clause also check. On `Int.Properties` and `AbGroup.Base` the projection
mode's instruction counts changed by −0.05% and 0.00%. A projection-mode
differential on 28 Cubical modules gave identical results. See the
[measurements](../bench/history/2026_12_14_projection_demand/README.md).
