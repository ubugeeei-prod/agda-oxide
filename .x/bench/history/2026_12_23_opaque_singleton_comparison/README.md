# Compare a withheld function and a variable at a singleton

Release A (d0c57db1e) and B (the [change](../../../decisions/3671_opaque_singleton_comparison.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5300 and 1.5275 seconds
of user CPU. Maximum resident sizes were 204668928 and 205062144
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9100
and 2.8425 seconds with peak resident sizes of 286916608 and 285982720 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4525 and 1.4125 seconds
with peak resident sizes of 204750848 and 205684736 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9450 and 2.9100 seconds
with peak resident sizes of 286474240 and 286212096 bytes.

User CPU changed by -0.2% and -2.8% for Substitution, and by
-2.3% and -1.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
