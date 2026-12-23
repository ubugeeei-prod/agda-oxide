# Check the store before opening methods over a shared structure

Release A (8050ed70e) and B (the [change](../../../decisions/3835_shared_structure_methods.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4875 and 1.5800 seconds
of user CPU. Maximum resident sizes were 205029376 and 205553664
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.2000
and 3.2350 seconds with peak resident sizes of 276611072 and 275611648 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5725 and 1.5925 seconds
with peak resident sizes of 205422592 and 205209600 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 3.2425 and 3.1750 seconds
with peak resident sizes of 276578304 and 277168128 bytes.

User CPU changed by 6.2% and 1.3% for Substitution, and by
1.1% and -2.1% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## CounitalCopy proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Category.Monoidal.Construction.Kleisli.CounitalCopy` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 114:26 | 299.33 | 204.47 | 3.99 | 8519663616 | 1736414197660 |
| B | pass | 183.69 | 116.78 | 2.44 | 3942154240 | 924522851329 |

The reference check finished 400 definitions and used 54% less peak
resident memory than the aborted run. These measurements compare
different outcomes. The control runs include a 6.2% increase in mean
user CPU time on Substitution with less than 0.2% change in retired
instructions.
