# Keep the original module annotation for getContext

Release A (d6c288e82) and B (the [change](../../../decisions/3634_written_parameter_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5600 and 1.5375 seconds
of user CPU. Maximum resident sizes were 205455360 and 204636160
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.7450
and 2.7400 seconds with peak resident sizes of 287047680 and 286146560 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1600 and 1.1275 seconds
with peak resident sizes of 204832768 and 204587008 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.1750 and 2.1425 seconds
with peak resident sizes of 285458432 and 285851648 bytes.

User CPU changed by -1.4% and -2.8% for Substitution, and by
-0.2% and -1.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.
