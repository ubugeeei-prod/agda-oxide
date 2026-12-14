# Reflected pattern lambdas in ByEq

[Decision 1428](../../../decisions/1428_reflected_clauses.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,274](../2026_12_15_typed_reasoning/current.txt)
plus 1 newly verified path brings the total to **3,275 of 9,424** (34.75%), including
87 [explicit-root checks](../2026_12_15_explicit_roots/README.md).
The additions are independent of Cubical. With a single revision
the totals are 3,222 for v0.9, 3,225 for 2d159b4d and 3,273 for f92da774.

Standard library meta reaches **45 of 75**. Before ff6f65e6,
Tactic/ByEq.agda stopped at 28:7 on a reflected pattern lambda.
All four modes now report 23 definitions with identical stdout and
empty stderr. Use these roots for both this check and the cost control.

```sh
ag2o check --jobs 1 --diagnostics compact --eval-mode "$MODE" \
  --include .x/fixtures/git/standard_library/src \
  --include .x/fixtures/git/standard_library_classes \
  --include .x/fixtures/git/standard_library_meta \
  .x/fixtures/git/standard_library_meta/Tactic/ByEq.agda
```

In a clean export of these three pins, register the library files in a
private list. Agda 2.8.0 accepted the original with
`agda --library-file="$LIBRARIES" --no-default-libraries Tactic/ByEq.agda`.
Adding --double-check failed in the dependency
standard_library_classes/Class/Functor/Core.agda:31 on variable
generalization (Level !=< __DUMMY_DOM__). The reduced cases passed
that additional comparison.

## Control

Replace the input with Tactic/Solver/Ring/Core.agda. All runs with
the pinned compiler in reference mode under /usr/bin/time -lp gave
identical output for 106 definitions.

| Build | User seconds | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| Before | 4.73 | 352387072 | 40399889755 |
| After | 4.72 | 352845824 | 40364006489 |
| After | 4.76 | 352206848 | 40405222302 |
| Before | 4.84 | 352370688 | 40423951680 |

No consistent performance change is apparent.
