# Solve a pruned function body at a lifted unit

Release A (a5e614a6c) and B (the [change](../../../decisions/2796_pruned_lifted_unit.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 0.8100 and 0.8225 seconds
of user CPU. Maximum resident sizes were 201588736 and 201670656
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.9025
and 1.7975 seconds with peak resident sizes of 297746432 and 295092224 bytes.
