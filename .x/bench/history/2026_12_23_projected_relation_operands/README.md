# Keep trailing operands of a projection with an opaque receiver

Release A (58004492a) and B (the [change](../../../decisions/3626_projected_relation_operands.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5300 and 1.5175 seconds
of user CPU. Maximum resident sizes were 205127680 and 204800000
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.6675
and 2.5675 seconds with peak resident sizes of 286851072 and 285868032 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.1925 and 1.2625 seconds
with peak resident sizes of 204652544 and 206127104 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6775 and 2.8275 seconds
with peak resident sizes of 286457856 and 286425088 bytes.

User CPU changed by -0.8% and 5.9% for Substitution, and by
-3.7% and 5.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.
