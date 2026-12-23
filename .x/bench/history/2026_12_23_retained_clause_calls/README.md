# Inspect retained proofs before quoting a solved application

Release A (5e2c8d02f) and B (the [change](../../../decisions/3726_retained_clause_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6625 and 1.6675 seconds
of user CPU. Maximum resident sizes were 205471744 and 205733888
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2950
and 3.2900 seconds with peak resident sizes of 290963456 and 290111488 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6975 and 1.7325 seconds
with peak resident sizes of 205193216 and 205242368 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2575 and 3.2275 seconds
with peak resident sizes of 290652160 and 289865728 bytes.

User CPU changed by 0.3% and 2.1% for Substitution, and by
-0.2% and -0.9% for Function-universe. These controls include
other activity on the host and establish no general speedup.
