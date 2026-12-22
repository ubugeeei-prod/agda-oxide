# Recover an inferred map after comparing singleton indices

Release A (37d0a70a5) and B (the [change](../../../decisions/3663_inferred_maps_at_singletons.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5100 and 1.5025 seconds
of user CPU. Maximum resident sizes were 205176832 and 204636160
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8675
and 2.9100 seconds with peak resident sizes of 286474240 and 286556160 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4000 and 1.3900 seconds
with peak resident sizes of 204816384 and 205471744 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9525 and 2.9425 seconds
with peak resident sizes of 286228480 and 286785536 bytes.

User CPU changed by -0.5% and -0.7% for Substitution, and by
1.5% and -0.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
