# Distinguish rigid continuations from the return postulate

Calf's probabilistic choice example stalled when matching the right unit
rule before the left unit rule. Applying a continuation to a fresh local
revealed a case split blocked on a local or on an operation of locals.
Neither expression can reduce to the expected postulate in that context.

Under the existing nondependent, non-eta result check, allow a negative
match for a unary case tree with no builtin or rewrite rules. Inspect at
most one nested rigid operation without rewrite rules. Charge each operand
and require bare local arguments. Leave flexible blockers and other
continuations undecided.

Agda 2.8.0 and the checker accept the direct and nested natural number
examples and reject replacing the branch result with a fixed return.
The rewriting, evaluation, unification and declaration suites passed.
The [package runs](../bench/history/2026_12_19_rigid_continuations/README.md)
cover the four evaluators and the prior Calf successes.

How should dependent result types be compared when a continuation ignores
its argument? Leave that case outside this rule.
