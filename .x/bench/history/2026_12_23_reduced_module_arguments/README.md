# Expose module arguments in reduced equalities

Release A (e5d058810) and B (the [change](../../../decisions/3618_reduced_module_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4525 and 1.3100 seconds
of user CPU. Maximum resident sizes were 206241792 and 205225984
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9275
and 2.9000 seconds with peak resident sizes of 286785536 and 286507008 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4275 and 1.4250 seconds
with peak resident sizes of 205094912 and 204619776 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.0975 and 2.0225 seconds
with peak resident sizes of 285491200 and 287358976 bytes.

User CPU changed by -9.8% and -0.2% for Substitution, and by
-0.9% and -3.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
