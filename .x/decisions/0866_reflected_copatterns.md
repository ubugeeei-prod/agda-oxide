# Unquote projection clauses in a record value

On the [corrected Cubical checkout](../bench/history/2026_12_12_package_coverage_28c1a3f4/README.md#cubical-after-the-upstream-correction),
484 checks first stopped at Functions.Embedding:376. The strictEquiv
macro constructs a reflected lambda with two clauses. One defines the
forward function. The other defines the proof field of a nested record
without eta. Constructing a pair directly would lose the latter's
copattern reduction rule.

Use the existing generated projection resolver and clause planner.
When unifying a pattern lambda with the tactic hole, obtain the common
type from the hole before planning the fields. The planner checks
field identities, coverage, dependencies and bodies. Only explicit
projection paths with empty telescopes and an empty argument list
use this new route. The callbacks require the original environment
and are removed on exit. Reject this form inside catchTC because its
auxiliary definitions cannot be rolled back there.

The two functions passed to the macro reorder dependent pairs. Checking
their patterns before checkType fixes the two families can specialize
the result to projections of the input. Let an unannotated pattern
operand wait on an open domain or codomain using the existing postponed
lambda checks. The enclosing declaration must still resolve it. See the
[permutation specification](0863_reflected_pair_permutation.md).

Agda 2.8.0 with double checking and agx both accept the reduced dependent
round trip and nested projection case. Both reject the wrong inverse,
an omitted field, a projection belonging to another record, a string
in a natural field, an out-of-scope variable and a hidden projection.
The [native cases](../../agda-oxide/semantics/elab/reflection/metaprograms_test.ml)
cover both argument orders of unify. Both checkers accept the original
Embedding module on this checkout under ordinary package checking.
See the [paired control](../bench/history/2026_12_12_reflected_copatterns/README.md).
