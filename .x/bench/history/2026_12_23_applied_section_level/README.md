# Check the level of a section applied to a single record

Release A (e22b533c6) and B (the [change](../../../decisions/3652_applied_section_level.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.1625 and 1.2875 seconds
of user CPU. Maximum resident sizes were 204898304 and 205881344
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8225
and 2.9050 seconds with peak resident sizes of 286736384 and 286998528 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2750 and 1.2700 seconds
with peak resident sizes of 204783616 and 204832768 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4400 and 2.5300 seconds
with peak resident sizes of 286916608 and 286851072 bytes.

User CPU changed by 10.8% and -0.4% for Substitution, and by
2.9% and 3.7% for Function-universe. These controls include
other activity on the host and establish no general speedup.
