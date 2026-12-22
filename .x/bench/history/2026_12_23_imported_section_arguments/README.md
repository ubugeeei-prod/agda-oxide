# Keep arguments from separately loaded modules

Release A (5aa9c1707) and B (the [change](../../../decisions/3635_imported_section_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4200 and 1.4350 seconds
of user CPU. Maximum resident sizes were 204996608 and 204980224
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9250
and 2.9500 seconds with peak resident sizes of 288620544 and 286474240 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.3250 and 1.2875 seconds
with peak resident sizes of 204554240 and 204668928 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3125 and 2.2950 seconds
with peak resident sizes of 285835264 and 285425664 bytes.

User CPU changed by 1.1% and -2.8% for Substitution, and by
0.9% and -0.8% for Function-universe. These controls include
other activity on the host and establish no general speedup.
