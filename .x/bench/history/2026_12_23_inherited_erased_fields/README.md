# Copy inherited fields at their declared quantity

Release A (48be1a869) and B (the [change](../../../decisions/3670_inherited_erased_fields.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3950 and 1.4450 seconds
of user CPU. Maximum resident sizes were 204816384 and 204734464
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8825
and 2.9075 seconds with peak resident sizes of 286277632 and 286244864 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.2750 and 1.2875 seconds
with peak resident sizes of 204767232 and 204652544 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3150 and 2.3375 seconds
with peak resident sizes of 285310976 and 284491776 bytes.

User CPU changed by 3.6% and 1.0% for Substitution, and by
0.9% and 1.0% for Function-universe. These controls include
other activity on the host and establish no general speedup.
