# Preserve record calls at solved indices of inverted proofs

Release A (c1fbf8593) and B (the [change](../../../decisions/3542_solved_record_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5700 and 1.5275 seconds
of user CPU. Maximum resident sizes were 204570624 and 204718080
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0375
and 3.0475 seconds with peak resident sizes of 278200320 and 277528576 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6975 and 1.6950 seconds
with peak resident sizes of 204455936 and 204390400 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.1250 and 3.1125 seconds
with peak resident sizes of 278396928 and 278708224 bytes.
A separate diagnostic build and run overlapped the repeat. Function-universe
used 0.0100 seconds more CPU in the initial comparison and 0.0125 seconds
less in the repeat. Its repeat peak increased by 311,296 bytes. Substitution's
initial peak rose by 147,456 bytes.
