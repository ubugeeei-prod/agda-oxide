# Distinguish a changed continuation argument

Calf's Decalf.Basic binds a return value to a continuation that returns
two successors of its argument. The [constant continuation test](2426_constant_continuations.md)
could not tell this lambda apart from the opaque function in the eta rule,
so it blocked the beta rule.

Open the lambda on a fresh rigid variable at the current comparison depth,
as in [2430](2430_repeated_families.md). Keep the nondependent result
check. When the head and arity agree, compare the final argument with
that variable only at a relevant datatype domain without eta. A definite
mismatch allows the next rule. Preserve blockers and leave an inconclusive
comparison undecided. The ordinary evaluator charges the body and the
argument comparison to its step and depth budgets.

Agda 2.8.0 with --double-check and the native tests accept the successor
result and reject the unchanged one. A separate negative test checks
that a singleton eta record cannot justify a fallback. Determining a
positive eta match for general lambda bodies remains open.
See the [control measurements](../bench/history/2026_12_18_continuation_arguments/README.md).
