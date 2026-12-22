# Share nested operations when reading a pair solution

Release A (e2f3ee568) and B (the [change](../../../decisions/3641_nested_operation_readback.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5150 and 1.5875 seconds
of user CPU. Maximum resident sizes were 205373440 and 205209600
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0950
and 3.0450 seconds with peak resident sizes of 286736384 and 286834688 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3900 and 1.3950 seconds
with peak resident sizes of 204652544 and 204685312 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8450 and 2.7350 seconds
with peak resident sizes of 286507008 and 285589504 bytes.

User CPU changed by 4.8% and 0.4% for Substitution, and by
-1.6% and -3.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
