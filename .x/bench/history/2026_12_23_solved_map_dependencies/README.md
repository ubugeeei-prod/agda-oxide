# Check the dependencies of solved maps beyond the readback limit

Release A (d77c1105d) and B (the [change](../../../decisions/3691_solved_map_dependencies.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2375 and 1.3950 seconds
of user CPU. Maximum resident sizes were 204865536 and 204898304
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9325
and 2.9475 seconds with peak resident sizes of 291192832 and 289931264 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2275 and 1.2475 seconds
with peak resident sizes of 204881920 and 204816384 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.5950 and 2.5100 seconds
with peak resident sizes of 289259520 and 289652736 bytes.

User CPU changed by 12.7% and 1.6% for Substitution, and by
0.5% and -3.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
