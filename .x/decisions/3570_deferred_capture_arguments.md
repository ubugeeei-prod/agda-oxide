# Compare completed deferred applications in closure environments

Direct comparison of two closures can stop at distinct pending
cells even when both describe the same application. Forcing the
two bodies separately in Circle.Induction then compares the same
transport proofs under several binders.

Use the [completed equation rule](3407_pending_equation_graphs.md)
when directly comparing captures in unique inference. Check the
completed callee and its original spine. The evaluator's mutable
reduct cache is not evidence of equality. Keep the existing
comparison budget and retain the ordinary fallback for an
unfinished definition, a different callee or a different argument.

The focused suite passed 420 cases, including distinct pending cells,
changed arguments and callees, an unfinished function, the
solution-independent capture probe and lossy inference. In diagnostic
runs the checker reached the same solution count in Circle.Induction
with more fuel remaining, but still exhausted the default budget in
a later comparison. The full induction proof remains open.

See the [control measurements](../bench/history/2026_12_22_deferred_capture_arguments/README.md).
