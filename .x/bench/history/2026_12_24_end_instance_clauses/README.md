# Inspect local definitions before expanding inferred records

Release A (01e897e98) and B (the [change](../../../decisions/3819_end_instance_clauses.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.6100 and 1.6325 seconds
of user CPU. Maximum resident sizes were 205471744 and 205307904
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 2.9600
and 2.9525 seconds with peak resident sizes of 276709376 and 278822912 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.4725 and 1.4675 seconds
with peak resident sizes of 205127680 and 205455360 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.4975 and 2.2275 seconds
with peak resident sizes of 276791296 and 277495808 bytes.

User CPU changed by 1.4% and -0.3% for Substitution, and by
-0.3% and -10.8% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## End proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Parameterized` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 213:7 | 121.76 | 71.92 | 1.34 | 2623537152 | 666192117789 |
| Inspection only | 186:26 | 228.47 | 166.82 | 2.54 | 6584975360 | 1433401961336 |
| Settlement | 199:26 | 102.26 | 97.33 | 1.24 | 3640033280 | 987866529352 |
| 32 bodies | 199:26 | 120.01 | 99.16 | 1.41 | 3605299200 | 961380067444 |
| 64 bodies | pass | 94.65 | 64.19 | 1.06 | 2822307840 | 607484225546 |
| B | pass | 90.76 | 62.81 | 0.88 | 2806300672 | 607139440105 |

The inspection-only build changed deferred call comparison. Settlement
added the larger dependency walk. The next two builds added the local
clause scan, first with 32 bodies and then 64. B also walks operand lists
and spines directly. Builds A and B differ by -12.7% in user CPU,
-8.9% in retired instructions and 7.0% in peak RSS. A stopped
at the resource limit. B completed all 756 definitions. The earlier
controls compare equal successful results. The target figures include
the additional work of finishing the module.
