# Reuse shorter rigid comparisons in dependent pairs

Release A (45c873571) and B (the [change](../../../decisions/3690_rigid_comparison_cost.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4800 and 1.4650 seconds
of user CPU. Maximum resident sizes were 204881920 and 205144064
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9825
and 2.9825 seconds with peak resident sizes of 290160640 and 290816000 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4150 and 1.4250 seconds
with peak resident sizes of 204865536 and 204652544 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4225 and 2.4200 seconds
with peak resident sizes of 288636928 and 288800768 bytes.

User CPU changed by -1.0% and 0.7% for Substitution, and by
0.0% and -0.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.
