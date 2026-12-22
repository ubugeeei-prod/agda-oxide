# Retain caller arguments across closed tactic wrappers

Release A (7961a3f9e) and B (the [change](../../../decisions/3611_tactic_caller_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4375 and 1.5500 seconds
of user CPU. Maximum resident sizes were 204587008 and 204587008
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8975
and 2.8275 seconds with peak resident sizes of 287621120 and 286048256 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1900 and 1.1850 seconds
with peak resident sizes of 204505088 and 206225408 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.1100 and 2.1100 seconds
with peak resident sizes of 285491200 and 285310976 bytes.

User CPU changed by 7.8% and -0.4% for Substitution, and by
-2.4% and 0.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
