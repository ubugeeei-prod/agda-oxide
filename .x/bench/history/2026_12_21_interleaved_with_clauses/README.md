# Keep adjacent with-clauses together in interleaved blocks

Release A (689fc5908) and B (the [change](../../../decisions/3223_interleaved_with_clauses.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5725 and 1.6000 seconds
of user CPU. Maximum resident sizes were 201834496 and 202014720
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9525
and 3.0025 seconds with peak resident sizes of 278233088 and 278102016 bytes.

The first runs overlapped the native suite. Mean user CPU rose by
1.7% on both controls. In a second run in the same alternating order,
[Substitution](substitution_repeat.tsv) averaged 1.6350 and 1.6450 s
(+0.6%), with peak RSS of 203112448 and 201949184 bytes.
[Function-universe](function_universe_repeat.tsv) averaged 2.9875 and
2.9900 s (+0.1%), with peak RSS of 277053440 and 277364736 bytes.
Outputs matched on both repeats. These controls measure general
checking overhead. The intermediate value proof itself only completed
on B, so it supplies no equal-output time comparison.
