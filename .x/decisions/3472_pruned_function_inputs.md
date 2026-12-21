# 3472. Preserve family arguments when pruning a function type

In the empty case of `directedness-lemma` the chosen index
also occurs as a local argument of the inferred predicate.
Normalizing the right side of the equation before pruning
removed eight arguments of its twelve-argument metavariable.
The retained calls in a later comparison still required some of
those parameters.

For a function type in ordinary lossy inference collect free
variables using signature quotation. Keep the operands of
retained calls, including in the domain. The same pruning
rule still drops parameters absent from this representation.
Leave path, rewriting, capture and unique inference unchanged.
The regression checks both inference policies and verifies
that the new head still needs a solution.

The next bottleneck is comparison of two relations that
return pairs of a carrier and a proof. Can the carrier comparison
avoid redundant work on the proof? See the
[measurements](../bench/history/2026_12_22_pruned_function_inputs/README.md).
