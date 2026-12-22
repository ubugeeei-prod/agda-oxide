# Preserve constructor endpoints during weak head reduction

Release A (14ed0de9c) and B (the [change](../../../decisions/3616_reduced_constructor_equalities.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5875 and 1.5950 seconds
of user CPU. Maximum resident sizes were 205029376 and 204718080
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0575
and 3.0200 seconds with peak resident sizes of 285786112 and 286146560 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6075 and 1.6150 seconds
with peak resident sizes of 204603392 and 204963840 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0725 and 3.0425 seconds
with peak resident sizes of 287277056 and 285425664 bytes.

User CPU changed by 0.5% and 0.5% for Substitution, and by
-1.2% and -1.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
