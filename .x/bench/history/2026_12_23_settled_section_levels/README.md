# Check applied sections under settled module parameters

Release A (a344ebf93) and B (the [change](../../../decisions/3654_settled_section_levels.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5050 and 1.5200 seconds
of user CPU. Maximum resident sizes were 204783616 and 204947456
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9525
and 2.9225 seconds with peak resident sizes of 286621696 and 285655040 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4500 and 1.4550 seconds
with peak resident sizes of 205291520 and 204898304 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7200 and 2.5025 seconds
with peak resident sizes of 285966336 and 286916608 bytes.

User CPU changed by 1.0% and 0.3% for Substitution, and by
-1.0% and -8.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
