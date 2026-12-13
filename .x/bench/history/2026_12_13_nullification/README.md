# Nullification and truncation

[The implementation](../../../decisions/1045_nullification.md) adds
four roots to the [previous 490](../2026_12_13_pushout_induction/README.md)
on Cubical f92da774. Check the files together using two workers and
each of reference, native, cached and projection evaluation. The
four modes returned identical output.

| Module | Definitions |
| --- | ---: |
| HITs.Nullification.Properties | 59 |
| HITs.Nullification.Topological | 14 |
| HITs.Nullification | 0 |
| HITs.Truncation.FromNegTwo.Base | 2 |

Agda 2.8.0 checked all [494 imports](checked.txt) using the
[importer procedure](../2026_12_13_reflected_set/README.md)
with Checked234 and SHA-256
`b81301b3e162f647bc77c1c26da06144b6254f0c241155faa04d677cfa961a52`.
The preceding 484 roots passed together on 9dd80c9b with eight
workers. All 13 additions from bounded conaturals through pushout
induction passed together on b578eeb7 with six workers (680 definitions).

## Evaluator checks

All four modes agreed with Agda 2.8.0 using double checking on eight
positive and twelve negative examples. These cover inferred paths,
functions, direct and nested recursion, lifted helpers and constant
corners. Two bad local helpers fail termination in agx and endpoint
checking in Agda. All modes also produced identical output on the
171 pinned Cubical v0.9 successes and 103 agda2hs roots with three
workers per package.

## Equal-output control

Repeat the [control](../2026_12_13_pushout_flattening/README.md#equal-output-control)
against b578eeb7. Both builds checked HITs.FiniteMultiset.Properties
and HITs.S2.Base with identical output. Across [eight pairs](pairs.csv)
median wall time moved from 865 to 860 ms and median user time from
825 to 820 ms. Median peak RSS moved from 130,088,960 to 130,007,040
bytes and median retired instructions increased 0.04%.
