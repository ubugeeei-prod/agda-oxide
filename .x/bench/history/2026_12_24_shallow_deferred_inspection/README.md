# Inspect large arguments before unfolding shallow deferred calls

Release A (005d08e79) and B (the [change](../../../decisions/3813_shallow_deferred_inspection.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6700 and 1.7350 seconds
of user CPU. Maximum resident sizes were 205209600 and 205078528
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0825
and 3.0900 seconds with peak resident sizes of 275890176 and 275431424 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6475 and 1.6750 seconds
with peak resident sizes of 205291520 and 205275136 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.9925 and 3.0075 seconds
with peak resident sizes of 275333120 and 276267008 bytes.

User CPU changed by 3.9% and 1.7% for Substitution, and by
0.2% and 0.5% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## End proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Parameterized` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| B | 213:7 | 121.76 | 71.92 | 1.34 | 2623537152 | 666192117789 |
| A | 213:47 | 115.31 | 80.98 | 1.26 | 2822553600 | 757421874315 |

Both exited 3. The new build reached the next comparison at 213:7.
It retired fewer instructions and used less user CPU, but spent more
wall time under concurrent load. The two runs stopped at different
comparisons. Neither gives a time to successful completion.
