# Read back a blocked proof repeated with its parameter

Release A (0bf737534) and B (the [change](../../../decisions/3681_alternating_blocked_proofs.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4600 and 1.5425 seconds
of user CPU. Maximum resident sizes were 204750848 and 204800000
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9725
and 2.7950 seconds with peak resident sizes of 289357824 and 290684928 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4200 and 1.4875 seconds
with peak resident sizes of 204832768 and 205045760 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9250 and 2.9200 seconds
with peak resident sizes of 288718848 and 289734656 bytes.

User CPU changed by 5.7% and 4.8% for Substitution, and by
-6.0% and -0.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
