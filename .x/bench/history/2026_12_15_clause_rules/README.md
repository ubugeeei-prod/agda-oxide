# Clause and abstraction module boundaries

For [decision 1627](../../../decisions/1627_clause_and_abstraction_rules.md),
compare the native build at `4cfd3a262` with the split modules on the
same base using the pinned OxCaml. Give both builds the original
`clauses.agda` and `abstraction.agda` bytes to keep the work identical.

Call `Check.run` with fresh checking state, reusing the input and including
import resolution. Each round uses reference, cached, native and projection
in order. Time two rounds after one warm-up round, alternating build order
across five trials. Record reference allocation per call. For instructions
and peak footprint, measure five separate processes of two rounds with
`/usr/bin/time -lp` and no warm-up.

| Root | Build | Bytes per call | CPU ms for eight checks | Median instructions | Median peak bytes |
| --- | --- | ---: | --- | ---: | ---: |
| Clauses | Before | 111,053,840 | 567.599, 648.011, 588.881, 614.594, 600.748 | 3,989,704,848 | 26,263,936 |
| Clauses | After | 111,208,144 | 566.287, 565.805, 630.471, 592.650, 590.641 | 3,994,797,957 | 25,559,448 |
| Abstraction | Before | 11,713,464 | 68.853, 65.221, 70.976, 68.346, 61.549 | 468,469,672 | 15,663,488 |
| Abstraction | After | 11,733,072 | 63.913, 79.895, 69.737, 67.808, 64.120 | 466,118,800 | 15,647,104 |

The clause proof checked 608 declarations in 79,404 steps and the
abstraction proof checked 113 in 9,602. Both report `Resource` one step
short in all four modes. Reference allocation rose by 0.14% and 0.17%
respectively. Median CPU moved by −1.68% and −0.79%. Median instructions
moved by +0.13% and −0.50%. These differences are small relative to the
spread in timings.
