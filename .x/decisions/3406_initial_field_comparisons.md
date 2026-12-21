# Reuse expensive field comparisons before the first assignment

A solving walk can compare the same nested pair several times before
assigning its first metavariable. Sharing the evaluator's lambda
openings still leaves the work of comparing each pair of images.

Allow the eight existing entries to record expensive completed
comparisons in unique inference while openings are reusable. Require
the full 65,536 steps for admission then. Keep the lower threshold
after an assignment. Require the same ordered inputs and unchanged
state including argument observations. Do not share across equations,
rewriting, endpoint reads or operand capture.

The regression checks the cost threshold, distinct arguments, changed
images and invalidation on assignment. Equality's `Erased/Level-2`
still exhausts its budget with deferred calls. Do not count it yet.

See the [control measurements](../bench/history/2026_12_21_initial_field_comparisons/README.md).
