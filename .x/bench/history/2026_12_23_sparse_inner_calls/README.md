# Keep scoped inner calls in an oversized solution

Release A (5b7bcdc7f) and B (the [change](../../../decisions/3646_sparse_inner_calls.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2500 and 1.3075 seconds
of user CPU. Maximum resident sizes were 204865536 and 204963840
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0400
and 2.9975 seconds with peak resident sizes of 287490048 and 286834688 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5150 and 1.5175 seconds
with peak resident sizes of 204898304 and 204685312 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9525 and 2.9875 seconds
with peak resident sizes of 286343168 and 285638656 bytes.

User CPU changed by 4.6% and 0.2% for Substitution, and by
-1.4% and 1.2% for Function-universe. These controls include
other activity on the host and establish no general speedup.
