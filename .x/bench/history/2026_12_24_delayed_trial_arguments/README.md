# Remember unrecoverable argument delays within a lossy equation

Release A (b088e6901) and B (the [change](../../../decisions/3844_delayed_trial_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.3575 and 1.3925 seconds
of user CPU. Maximum resident sizes were 205619200 and 205963264
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0425
and 3.0425 seconds with peak resident sizes of 275578880 and 274710528 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5975 and 1.6050 seconds
with peak resident sizes of 205176832 and 204931072 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.5700 and 2.1425 seconds
with peak resident sizes of 276463616 and 275775488 bytes.

User CPU changed by 2.6% and 0.5% for Substitution, and by
0.0% and -16.6% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Fubini proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Diagram.End.Fubini` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 105:36 | 138.20 | 81.46 | 1.75 | 3162144768 | 700709620277 |
| B | 105:36 | 118.73 | 74.46 | 4.91 | 3088482304 | 704408807322 |

Both processes exhausted the default checking budget at 105:36.
The second used fewer user CPU seconds and more system CPU seconds
and retired more instructions. Concurrent workloads differed, so the
measurements do not establish a whole-file speedup. Neither run earns
coverage credit.

In separate diagnostic builds, read the remaining steps at the two
consecutive comparisons of the composition builder at depth two,
first at origin 2249 and then at 1934 in the Fubini root. Both
intervals spent 9,450,984 steps in A and 4,662,638 in B. At the
first origin A went from 63,390,559 to 53,939,575 and B went from
63,390,559 to 58,727,921. These are local differences within the
same overall budget.
