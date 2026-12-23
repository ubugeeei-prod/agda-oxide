# Inspect solved functor arguments before expanding wrapped proofs

Release A (cab92b4b3) and B (the [change](../../../decisions/3826_wrapped_builder_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6050 and 1.6725 seconds
of user CPU. Maximum resident sizes were 204963840 and 205373440
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.8500
and 2.8850 seconds with peak resident sizes of 276135936 and 276398080 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4000 and 1.3850 seconds
with peak resident sizes of 204931072 and 204685312 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.3575 and 2.4125 seconds
with peak resident sizes of 277872640 and 277839872 bytes.

User CPU changed by 4.2% and -1.1% for Substitution, and by
1.2% and 2.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Fubini proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Fubini` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 115:33 | 131.89 | 75.12 | 1.34 | 3156656128 | 691896586465 |
| B | 105:79 | 110.06 | 71.02 | 1.06 | 3164323840 | 699887548340 |

This proof checks from the right. The diagnostic trace passed the
first comparison at 115:33 with over 30 million steps remaining and
continued into the earlier expressions. Both release processes reached
the resource limit. B used 4.10 fewer user seconds but peaked 7,667,712
bytes higher and retired 1.2% more instructions. The two runs did
different work.
