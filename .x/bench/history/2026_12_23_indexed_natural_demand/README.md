# Evaluate indexed observations on demand

Release A (2fdf1ad75) and B (the [change](../../../decisions/3682_indexed_natural_demand.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4950 and 1.4700 seconds
of user CPU. Maximum resident sizes were 205062144 and 204816384
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9650
and 2.8600 seconds with peak resident sizes of 289832960 and 290635776 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1950 and 1.2100 seconds
with peak resident sizes of 204505088 and 204668928 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.2550 and 2.2825 seconds
with peak resident sizes of 288686080 and 288423936 bytes.

User CPU changed by -1.7% and 1.3% for Substitution, and by
-3.5% and 1.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
