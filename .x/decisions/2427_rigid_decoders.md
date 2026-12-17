# Restrict metavariable scope below a rigid decoder application

Calf.Data.BigO implicitly quantifies a dependent function. Inferring its
domain requires restricting an implicit family below val (U (F _)).
The presence of rules on val previously blocked that step even when
none could match.

Allow scope restriction only when every rule has a provable conflict
along a unary chain. Skip a common prefix of rule-free postulates.
Different opaque heads at the same position cannot become equal by
solving a metavariable deeper in that argument. Charge each comparison.
Variables, other pattern shapes, and heads with their own rules provide
no such evidence. The ordinary assignment and scope checks still apply.

Agda 2.8.0 with --double-check accepts the reduced goal using a disjoint
tag. Replacing it with the matching tag discards the family and leaves
an unsolved implicit argument. Both results have native regression tests.
Calf.Data.BigO checks 80 definitions in the four evaluator modes.
See the [measurements](../bench/history/2026_12_18_rigid_decoders/README.md).

The [spine specification](../../agda-oxide/semantics/core/unify/unify_rigid_patterns.agda)
proves that a witnessed clash survives independent substitutions at the
two open tails. The implementation recognizes the rigid prefix. The
specification assumes it as input.
