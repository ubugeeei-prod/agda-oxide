# Wait for a polymorphic map's record input

Release A (8a3717dec) and B (the [change](../../../decisions/3660_polymorphic_record_patterns.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4575 and 1.4700 seconds
of user CPU. Maximum resident sizes were 205750272 and 204619776
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9000
and 2.8700 seconds with peak resident sizes of 286441472 and 286146560 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1950 and 1.2075 seconds
with peak resident sizes of 204668928 and 204701696 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.1975 and 2.5125 seconds
with peak resident sizes of 285261824 and 285147136 bytes.

User CPU changed by 0.9% and 1.0% for Substitution, and by
-1.0% and 14.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.
