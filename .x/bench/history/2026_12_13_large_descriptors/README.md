# Large descriptors on upstream Cubical

Use the [previous procedure](../2026_12_13_reflected_set/README.md)
on `f92da774`. [Fifteen roots](targets.tsv) previously failed while
checking a reflected type against a finite universe.
Structures.LeftAction, Structures.MultiSet and Experiments.List
pass. The other twelve reach HITs.FiniteMultiset.Properties at 143:2,
where a path clause uses nested with-abstraction.

The four agx evaluators agreed on all three additions with two workers.
Append them to the previous list, sort by path and repeat the Agda
2.8.0 import check with module name Checked99. Agda accepted all 376.
The agx batch uses three workers.

## Control

Compare `014ef8eb` with [the sort change](../../../decisions/1012_large_descriptors.md)
on Tactics.NatSolver.Examples and Structures.Auto. Follow the
[paired procedure](../2026_12_13_unary_transport/README.md#equal-output-control)
with concurrent package checks. All pairs agreed on 25 and 36
definitions. [Eight measured pairs](pairs.csv) gave these medians.

| Build | Wall ms | User ms | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| 014ef8eb | 1,395 | 1,855 | 194,830,336 |
| Candidate | 1,355 | 1,845 | 195,092,480 |

The samples overlap. Median RSS grew by 256 KiB.
