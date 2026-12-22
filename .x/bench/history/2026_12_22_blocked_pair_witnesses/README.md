# Bound retries for blocked pairs and unary witnesses

Release A (a32afaeba) and B (the [change](../../../decisions/3573_blocked_pair_witnesses.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5925 and 1.6450 seconds
of user CPU. Maximum resident sizes were 204570624 and 204816384
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8975
and 2.8925 seconds with peak resident sizes of 277839872 and 278872064 bytes.

Repeat the alternating comparisons after the native checks. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5675 and 1.5600 seconds
with peak resident sizes of 204406784 and 204275712 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.8200 and 2.8375 seconds
with peak resident sizes of 279576576 and 279576576 bytes.

Substitution used 3.3% more user CPU, then 0.5% less. Function-universe
used 0.2% less, then 0.6% more. First-run peak residency rose by
245760 and 1032192 bytes respectively. On the repeats it fell for
Substitution and was unchanged for Function-universe. Shared machine
load varied. Both builds predate the independent pattern synonym
and abstract rewriting updates.
