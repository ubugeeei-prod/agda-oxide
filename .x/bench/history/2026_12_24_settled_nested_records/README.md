# Check local solutions before expanding nested record proofs

Release A (1630a0d70) and B (the [change](../../../decisions/3828_settled_nested_records.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.2200 and 1.2375 seconds
of user CPU. Maximum resident sizes were 205668352 and 205668352
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0950
and 3.0450 seconds with peak resident sizes of 275578880 and 276955136 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4875 and 1.4800 seconds
with peak resident sizes of 205258752 and 205242368 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0400 and 3.0825 seconds
with peak resident sizes of 276103168 and 276054016 bytes.

User CPU changed by 1.4% and -0.5% for Substitution, and by
-1.6% and 1.4% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## PointwiseTensor proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Functor.Monoidal.PointwiseTensor` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 662:11 | 146.59 | 145.46 | 0.79 | 2898460672 | 1714866205968 |
| B | pass | 185.33 | 132.52 | 1.83 | 2428207104 | 1079685856262 |

The completed check used 37% fewer instructions than the interrupted
check. These processes did different amounts of proof checking, so the
comparison measures the cost of reaching each outcome.
