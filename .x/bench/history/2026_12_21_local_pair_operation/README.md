# Infer arguments before a local pair operation loses a field

Release A (c2ddd9a77) and B (the [change](../../../decisions/3235_local_pair_operation.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5000 and 1.5250 seconds
of user CPU. Maximum resident sizes were 201932800 and 201801728
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9025
and 2.9125 seconds with peak resident sizes of 277004288 and 277331968 bytes.

Mean user CPU rose by 1.7% and 0.3% respectively. Peak RSS fell by
128 KiB on Substitution and rose by 320 KiB on Function-universe.
The time ranges overlap and instruction means differ by less than 0.1%.
