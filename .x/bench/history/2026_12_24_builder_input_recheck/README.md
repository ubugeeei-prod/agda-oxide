# Recheck record builder arguments after solving

Release A (982f6e84a) and B (the [change](../../../decisions/3833_builder_input_recheck.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.5950 and 1.6425 seconds
of user CPU. Maximum resident sizes were 205209600 and 205242368
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0925
and 2.9600 seconds with peak resident sizes of 276054016 and 276545536 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.6525 and 1.6275 seconds
with peak resident sizes of 205438976 and 204914688 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.0200 and 3.1200 seconds
with peak resident sizes of 276070400 and 276627456 bytes.

User CPU changed by 3.0% and -1.5% for Substitution, and by
-4.3% and 3.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Fubini proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Fubini` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 105:79 | 128.61 | 77.96 | 1.43 | 3165143040 | 700583178913 |
| B | 105:79 | 99.20 | 80.31 | 1.23 | 3156328448 | 699530868376 |

Both processes exhausted the same checking budget. User time increased
in this pair and retired instructions changed by less than 0.2%.
The local reduction in checking steps does not establish a speedup or
give file credit.
