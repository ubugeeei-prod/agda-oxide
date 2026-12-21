# Reuse completed calls after solving a metavariable

After an assignment, the conversion of an equality proof in
`Erased/Level-2` repeatedly expands the same applications. The
opening table cannot reuse a result from before the assignment.
The remaining reference steps run out while comparing those images.

Apply the existing comparison table for solved fields to nonempty
calls of the same function in unique inference. Both ordered input
graphs, including their arguments and computed images, must match.
Keep the eight-entry equation scope, depth and work limits, solution
and rollback counters, and the restrictions on effects and delays.
Leave lossy inference unchanged.

A regression counts comparison visits before and after solving,
changes an argument and an image separately, and changes the
solution state again. The pinned module now reaches the record
pattern at 700:40 with the default budget. It remains uncounted.

See the [control measurements](../bench/history/2026_12_21_solved_call_comparisons/README.md).
