# Reuse alternating operands within one application

A solution in Equality's `Container` repeats proof arguments in the
order A B A B. Evaluating a shared syntax node twice creates two value
graphs, so later quantity checks have to descend both. While collecting
an eager spine, reuse physically identical arguments within the same
environment. Handle A B A when the last A is itself an application.
Keep the right-to-left order of first evaluations and all argument slots.

The four evaluators agree on the argument order under two environments.
The test distinguishes equal results from shared syntax and checks that
capture, active rewrite rules and demand still visit operands separately.
Both Equality tactic roots passed. Retired instructions rose by under 1%
in each control comparison. The reference check of `Container` still
exhausts its budget at 440:18. Can readback preserve the original graph
when a blocked proof repeats with its parameter?

See the [control measurements](../bench/history/2026_12_23_paired_application_arguments/README.md).
