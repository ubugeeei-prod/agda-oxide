# Check dependent family binders in reflected telescopes

Release A (0fa687f65) and B (the [change](../../../decisions/3620_dependent_family_binders.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5200 and 1.5175 seconds
of user CPU. Maximum resident sizes were 204914688 and 205193216
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0875
and 3.1600 seconds with peak resident sizes of 287293440 and 287293440 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2075 and 1.2200 seconds
with peak resident sizes of 204996608 and 204521472 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4500 and 2.3800 seconds
with peak resident sizes of 285671424 and 286916608 bytes.

User CPU changed by -0.2% and 1.0% for Substitution, and by
2.3% and -2.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
