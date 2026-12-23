# Check for independent arguments before unfolding indexed results

Release A (efae465a5) and B (the [change](../../../decisions/3693_indexed_result_dependencies.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.7225 and 1.7925 seconds
of user CPU. Maximum resident sizes were 204832768 and 205160448
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.3375
and 3.3550 seconds with peak resident sizes of 288948224 and 288948224 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4925 and 1.5900 seconds
with peak resident sizes of 204718080 and 204849152 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2850 and 3.2350 seconds
with peak resident sizes of 288178176 and 289472512 bytes.

User CPU changed by 4.1% and 6.5% for Substitution, and by
0.5% and -1.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.
