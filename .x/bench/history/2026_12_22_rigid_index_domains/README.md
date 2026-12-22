# Keep variable arguments of rigid index domains

Release A (f9c5df9ab) and B (the [change](../../../decisions/3556_rigid_index_domains.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5350 and 1.5625 seconds
of user CPU. Maximum resident sizes were 203898880 and 204210176
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0300
and 3.0375 seconds with peak resident sizes of 278347776 and 277184512 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4925 and 1.5075 seconds
with peak resident sizes of 204259328 and 204324864 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.7775 and 2.7550 seconds
with peak resident sizes of 277905408 and 278806528 bytes.
Substitution took more user CPU in both groups. Function-universe
CPU time increased in the first and decreased in the second. Both
peak resident sizes increased in the repeat. Other builds were active.
