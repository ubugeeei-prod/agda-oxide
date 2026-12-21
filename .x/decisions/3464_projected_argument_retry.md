# 3464. Retry a projected argument when the record becomes known

In TypeTopology the comparison in `comparison₀₃` first asks for
the carrier of an unknown ordinal through a nested argument to
`sup`. The next argument contains the whole ordinal `ω₃` under
`∑³`. Aborting the trial on that first delay left the order proofs
open after unfolding.

Allow one unguarded projection equation one argument deeper in a
lossy trial. Keep the same binder level and inversion depth. Only
retry after solving the head, at the original argument depth. A
mismatch or another delay rolls back the trial. The normal image
comparison still applies. The regression checks both directions,
a contradictory projection and preservation of an earlier equation
under every evaluator.

Can the dependent ordinal examples now complete at the default
limits? See the
[measurements](../bench/history/2026_12_22_projected_argument_retry/README.md).
