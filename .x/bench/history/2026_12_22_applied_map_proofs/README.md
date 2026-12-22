# Bound retry searches through applied maps and their proofs

Release A (1584be1b1) and B (the [change](../../../decisions/3566_applied_map_proofs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5950 and 1.6050 seconds
of user CPU. Maximum resident sizes were 204242944 and 204341248
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0350
and 2.9850 seconds with peak resident sizes of 278937600 and 278282240 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5475 and 1.5650 seconds
with peak resident sizes of 204341248 and 204390400 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8900 and 2.8150 seconds
with peak resident sizes of 277921792 and 278167552 bytes.

Substitution used 0.6% and 1.1% more user CPU. Function-universe
used 1.6% and 2.6% less, with peak residency up 245760 bytes on
the repeat. Shared load affected elapsed time, including a 23.75 s
Substitution run. The controls show no uniform speedup.
