# Delay wide natural operands across checked calls

[Decision 1329](1329_threaded_proof_operands.md) traced the depth failure
in Cubical's root calculation to a binary search. Its recursive helper
forwards evidence along with the bounds. Evaluating the evidence before
each call unfolds structural recursion on a number larger than 10⁴⁰.
The search needs only the witness selected by a projection.

## Scope

Try [a private evaluator](../../agda-oxide/semantics/core/eval/eval_natural_demand.ml)
for an application at a clause leaf with no surplus arguments and a wide
natural in the newest binding. Use the existing eligibility check for
delayed operands. Operand capture, inference that preserves calls and
rewriting all require the ordinary evaluator.

Delayed terms close over their own environments. An argument that
forwards a variable reuses its cell. Constructor fields keep these cells
in the usual newest-first order. Splits, projections and arithmetic force
only the required cells. The attempt follows installed case trees and
reuses the existing natural builtins. Only a concrete natural can escape.
Sealed calls, neutral inputs, unsupported terms and other results return
control to ordinary evaluation of the original body. No suspension or
cached solution enters the session or survives a rollback.

Each attempt may spend at most half the remaining steps and at most
524,288 steps. It also limits added depth to 2,048 within the session
limit and visits at most 8,192 wide numbers. Each wide magnitude occupies
at most 4,096 bytes. A local limit abandons the attempt, restores the
entry depth and keeps the fuel charge. Runtime failures propagate.
The fallback can duplicate work on computations that reach a neutral
late. Measure such cases before extending eligibility.

## Verification

[Native tests](../../agda-oxide/semantics/core/eval/eval_natural_demand_test.ml)
forward a record through three calls, project both fields separately and
exercise a solved metavariable across rollback. Selecting the recursive
field still exhausts the configured depth. The
[colocated specification](../../agda-oxide/semantics/core/eval/eval_natural_demand.agda)
proves equivalence of eager and delayed projection through nested pairs
and forwarding, including invalid projections. Its scope is the projection
model with a total leaf evaluator. The implementation's case trees,
mutable cells and budgets are covered by executable checks.

[Measurements and negative control](../bench/history/2026_12_16_cubical_roots/README.md)
show all four modes checking both twenty-digit results and rejecting a
one-digit change to the expected cube root.
