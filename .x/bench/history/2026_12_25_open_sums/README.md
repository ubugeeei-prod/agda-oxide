# Successors of a small open sum in one call

Release builds, one job per process and the default step budget. The base is
`060e2d229`. The change is described under
[open natural addition](../../../decisions/0951_open_natural_addition.md).

`Definition/Typed/Consequences/Admissible/List` in graded-type-theory adds small
literals to open numbers, as in `2 + n`. With the base, one check made 15.2 million
calls of `_+_`, each for a single successor, and used up its 100 million steps.

| Step budget | Base | New |
| ---: | --- | --- |
| 100 million (default) | exhausted | checks in 88 s with a peak of 7.7 GB |
| 90 million | | exhausted |

The margin is below ten percent, so a small increase in cost would lose this module
again.

## Regressions

Every module was checked in its own process on a 32-vCPU testbox. No recorded module
is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_25_flat_arguments/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | 1,072 pass: 1,055 within 200 s, and 17 more with a limit of 480 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories, 501 recorded | all pass |

The 17 modules are the ones that needed a second run before. This time they took 239
to 331 s with 17 at once, against 128 to 172 s then. The machine was slower, not the
checker. Base and new, side by side on one testbox:

| Module | Base | New |
| --- | ---: | ---: |
| `HITs/FreeGroupoid/Properties` | 150.4 s | 148.3 s |
| `CW/Base` | 159.9 s | 162.0 s |

The times are user CPU seconds, from one run each.

## Counts

[One module](additions.txt) brings the [cumulative count](current.txt) of the 47
additional projects to **6,629 of 6,739** (98.37%), or 70.34% of all 9,424 files.
graded-type-theory reaches 460 of 472. The [52 pinned projects](projects.tsv) reach
8,602 of 12,343 (69.69%).
