# Compare blocked applications selected by the same field

Release A (5488f3c1e) and B (the [change](../../../decisions/3553_projected_order_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3250 and 1.1550 seconds
of user CPU. Maximum resident sizes were 204537856 and 204603392
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 1.8525
and 2.0550 seconds with peak resident sizes of 278872064 and 278462464 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9575 and 0.9700 seconds
with peak resident sizes of 204046336 and 204161024 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7375 and 1.7525 seconds
with peak resident sizes of 278069248 and 277479424 bytes.
The repeat increased both CPU times and Substitution peak memory.
Function-universe also took more CPU in the first group, which
overlapped concurrent builds.
