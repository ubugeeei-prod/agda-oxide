# Retain operands of relations projected from module parameters

Release A (7bc0603e8) and B (the [change](../../../decisions/3623_projected_relation_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4700 and 1.4650 seconds
of user CPU. Maximum resident sizes were 204898304 and 205209600
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9575
and 3.0300 seconds with peak resident sizes of 285851648 and 286670848 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1325 and 1.1775 seconds
with peak resident sizes of 204619776 and 205389824 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4800 and 2.4325 seconds
with peak resident sizes of 285753344 and 287162368 bytes.

User CPU changed by -0.3% and 4.0% for Substitution, and by
2.5% and -1.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
