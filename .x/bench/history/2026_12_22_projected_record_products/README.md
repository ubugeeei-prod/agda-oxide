# Compare the selected record types before their discarded proofs

The `PatchIsStone` source exhausted the standard budget at
`d36747a6a`. A diagnostic build attributed 52,403,479 steps
to the first complement comparison alone. A read-only trial
on the projected types exhausted the budget on this same
comparison. With ordinary conversion of the projected types
the release checked 595 definitions in each evaluator. The
reference run took 10.67 s wall and 9.69 s user CPU. Agda
2.8.0 checked the same pinned source in 16.35 s wall with
previously checked imports.

Lint, 2,519 named cases and 30 module system HIR comparisons
passed. The new test runs all four evaluators with a budget
of 32,768 steps and two separately built depth-16 neutral
trees. The projected record types agree in the first equation
and differ in their parameter in the second. Both results
are required with no postponements. All four evaluators
retained 1,610 definitions in PatchProperties.

The [ABBA controls](controls.tsv) compare the parent release
`tt399n` with `tt404n` using reference evaluation, one job,
compact diagnostics, default limits and `OCAMLRUNPARAM=o=25`.
All outputs matched.

| Control | Mean user s before | Mean user s after | Retired instructions | Peak RSS change in bytes |
| --- | ---: | ---: | ---: | ---: |
| Substitution | 1.745 | 1.750 | −0.16% | 0 |
| Function-universe | 3.260 | 3.260 | −0.01% | +65,536 |
| Bases | 2.770 | 2.790 | −0.03% | +147,456 |
| PatchProperties | 7.010 | 6.945 | −1.15% | −294,912 |
