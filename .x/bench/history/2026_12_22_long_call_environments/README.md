# Bound optional inspection of long call environments

The [ABBA controls](controls.tsv) compare the release at
`4a9f70365` (`tt362n`) with this change on `30c258298`
(`tt364n`). Each ran the reference evaluator with one job,
default checker limits, compact diagnostics and
`OCAMLRUNPARAM=o=25`. The outputs matched.

Mean user times for Abstract Binding Trees' `Substitution`,
Equality's `Function-universe` and TypeTopology's `Bases`
went from 1.760 to 1.750 s, 3.265 to 3.265 s and 2.780 to
2.770 s respectively. Peak RSS fell on all three. Mean retired
instructions fell 0.22% on the first, rose less than 0.01% on
the second and rose 0.02% on the third.

The [previously counted](../2026_12_21_unique_call_inspections/README.md)
`UCinHAOmega` exhausted the budget on `4a9f70365`. The candidate
checked 72 definitions in 0.92 s of user CPU in reference mode.
Both the source and its `UsingFunExt` index passed in all four
modes. No additional paths are counted here.

UniMath's `cartesian-products-set-quotients` exhausted the budget
on both builds, at 29.96 and 30.07 s elapsed with
`OCAMLRUNPARAM=o=16`. This regression from the earlier quotient
measurement remains open. Lint, 2,512 native cases and 30 module
system HIR comparisons passed.
