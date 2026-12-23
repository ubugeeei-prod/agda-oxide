# Inspect the dependencies of shared structures with local parameters

Release A (de886bdd8) and B (the [change](../../../decisions/3837_local_structure_arguments.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.4350 and 1.5275 seconds
of user CPU. Maximum resident sizes were 205012992 and 205307904
bytes respectively. Other checks ran concurrently.

The same [alternating order](function_universe.tsv) checked Equality's
`src/Function-universe.agda` with its manifest roots and the same
options. All eight outputs matched. Mean user CPU times were 3.0750
and 3.0600 seconds with peak resident sizes of 275857408 and 276627456 bytes.

A second series used the same order and workloads. Each group
of eight outputs agreed. [Substitution](substitution_sequential.tsv) averaged 1.5475 and 1.4575 seconds
with peak resident sizes of 205373440 and 204980224 bytes.
[Function-universe](function_universe_sequential.tsv) averaged 2.6375 and 2.6300 seconds
with peak resident sizes of 276463616 and 277413888 bytes.

User CPU changed by 6.4% and -5.8% for Substitution, and by
-0.5% and -0.3% for Function-universe. These controls include
other activity on the host and establish no general speedup.

## Kleisli proof

Run the [category command](../../../decisions/3808_categories_import_pairs.md)
on `Category.Restriction.Construction.Kleisli` with fresh release processes in the
order below. Column two gives the position of the resource diagnostic.

| Build | Position | Wall s | User s | System s | Peak RSS bytes | Instructions |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| A | 26:25 | 472.16 | 313.82 | 32.36 | 8939126784 | 2165030449670 |
| B | pass | 172.74 | 126.82 | 1.69 | 4028694528 | 1070553266629 |

The completed check used 55% less peak resident memory than the
interrupted one. System time varied considerably. Compare the outcomes
separately from the equal-output controls. Mean user time increased
by 6.4% for one Substitution series and fell in the other.
