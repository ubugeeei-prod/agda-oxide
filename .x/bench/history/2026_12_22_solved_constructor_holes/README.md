# Reduce solved reflection holes to nullary constructors

Release A (057f8fad7) and B (the [change](../../../decisions/3603_solved_constructor_holes.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4175 and 1.5850 seconds
of user CPU. Maximum resident sizes were 205553664 and 204816384
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6575
and 2.7575 seconds with peak resident sizes of 276135936 and 276070400 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5275 and 1.4925 seconds
with peak resident sizes of 205012992 and 205045760 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8050 and 2.7900 seconds
with peak resident sizes of 277217280 and 277299200 bytes.

User CPU changed by 11.8% and -2.3% for Substitution, and by
3.8% and -0.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.
