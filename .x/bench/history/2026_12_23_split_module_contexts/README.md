# Keep module parameters in a split clause

Release A (e353fcfa4) and B (the [change](../../../decisions/3633_split_module_contexts.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3275 and 1.3625 seconds
of user CPU. Maximum resident sizes were 204636160 and 204685312
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6925
and 2.8275 seconds with peak resident sizes of 286212096 and 287588352 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2075 and 1.1525 seconds
with peak resident sizes of 204521472 and 204718080 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4075 and 2.4350 seconds
with peak resident sizes of 285622272 and 285425664 bytes.

User CPU changed by 2.6% and -4.6% for Substitution, and by
5.0% and 1.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.
