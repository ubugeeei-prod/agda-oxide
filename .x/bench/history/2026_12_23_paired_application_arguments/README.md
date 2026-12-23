# Reuse alternating operands within one application

Release A (9ba968c8b) and B (the [change](../../../decisions/3680_paired_application_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2900 and 1.2900 seconds
of user CPU. Maximum resident sizes were 204750848 and 205062144
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8925
and 3.0000 seconds with peak resident sizes of 290193408 and 288931840 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3700 and 1.3625 seconds
with peak resident sizes of 204865536 and 205045760 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7000 and 2.6550 seconds
with peak resident sizes of 290095104 and 290177024 bytes.

User CPU changed by 0.0% and -0.5% for Substitution, and by
3.7% and -1.7% for Function-universe. These controls include
other activity on the host and establish no general speedup.
