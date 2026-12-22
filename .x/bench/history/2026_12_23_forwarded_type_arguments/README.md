# Follow solved projections before rebasing quoted arguments

Release A (fccd00006) and B (the [change](../../../decisions/3612_forwarded_type_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5525 and 1.5425 seconds
of user CPU. Maximum resident sizes were 204668928 and 204472320
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9775
and 2.9375 seconds with peak resident sizes of 285360128 and 285884416 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2175 and 1.2500 seconds
with peak resident sizes of 204472320 and 204783616 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3500 and 2.3525 seconds
with peak resident sizes of 285376512 and 285425664 bytes.

User CPU changed by -0.6% and 2.7% for Substitution, and by
-1.3% and 0.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.
