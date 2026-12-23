# Infer binary operations from mapped pair fields

Release A (c4df0d07f) and B (the [change](../../../decisions/3677_mapped_pair_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4850 and 1.3975 seconds
of user CPU. Maximum resident sizes were 205504512 and 205389824
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8725
and 2.8625 seconds with peak resident sizes of 291209216 and 290766848 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1600 and 1.1500 seconds
with peak resident sizes of 204685312 and 204701696 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.2625 and 2.4575 seconds
with peak resident sizes of 289505280 and 290439168 bytes.

User CPU changed by -5.9% and -0.9% for Substitution, and by
-0.3% and 8.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
