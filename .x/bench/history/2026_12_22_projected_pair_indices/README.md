# Resolve an instance indexing a paired proof

Release A (492a6ec8a) and B (the [change](../../../decisions/3552_projected_pair_indices.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1500 and 1.1700 seconds
of user CPU. Maximum resident sizes were 204357632 and 204865536
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.4575
and 2.4425 seconds with peak resident sizes of 278331392 and 277692416 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 0.9725 and 1.0025 seconds
with peak resident sizes of 204521472 and 204111872 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 1.7650 and 1.7775 seconds
with peak resident sizes of 277626880 and 277708800 bytes.
Substitution took more user CPU in both groups. The repeat also
increased Function-universe CPU time and peak memory. The first
group overlapped native compilation and had more timing variation.
