# Reuse erasure openings under rebuilt variable prefixes

Release A (7c065daf9) and B (the [change](../../../decisions/3687_erasure_variable_prefix.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3975 and 1.4050 seconds
of user CPU. Maximum resident sizes were 204963840 and 204750848
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.5375
and 2.5650 seconds with peak resident sizes of 289210368 and 288866304 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.0650 and 0.9575 seconds
with peak resident sizes of 204718080 and 204406784 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 4.1025 and 1.9775 seconds
with peak resident sizes of 288784384 and 288571392 bytes.

User CPU changed by 0.5% and -10.1% for Substitution, and by
1.1% and -51.8% for Function-universe. These controls include
other activity on the host and establish no general speedup.
