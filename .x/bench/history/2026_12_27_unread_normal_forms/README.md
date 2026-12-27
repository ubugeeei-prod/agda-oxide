# Normal forms that take too long to read

Release builds, one job per process and the default step budget of 100 million. The
base is `e158cf7ec`.

Five modules of TypeTopology now check, three of them because the checker
[leaves a normal form that takes too long to read](../../../decisions/3875_unread_normal_forms.md).

| Module | Base | Now |
| --- | --- | --- |
| `Groups/MoreGroupsArticle` | exhausted at 930:24 | checks |
| `Locales/LawsonLocale/PointsOfPatch` | exhausted at 137:42 | checks |
| `Locales/Spectrality/LatticeOfCompactOpens-Duality` | exhausted at 976:33 | checks |
| `Locales/StoneDuality/ForSpectralLocales`, `Groups/index` | exhausted in an import | check |

All but `Groups/index` were also tried with `--max-steps`, which limits every imported
module as well. They pass with 80 million steps and not with 70 million.

In stack samples of earlier builds that stopped at the same places, one kind of reading
back dominated each module:

| Module | Reading back | Samples |
| --- | --- | --- |
| `MoreGroupsArticle` | the types of copied members | 64% |
| `PointsOfPatch` | a reference in a generalized signature | 39% |
| `LatticeOfCompactOpens-Duality` | a solved argument, for the termination check | 49% |

## The limit for declared types

`MoreGroupsArticle` and `PointsOfPatch` check with every limit below. The two modules of
agda-categories checked on the base.

| Limit in steps | `Adjoint/Monadic/Crude` | `Category/Complete/Properties/SolutionSet` |
| --- | --- | --- |
| 2^19 | exhausted | exhausted |
| 2^21 | exhausted | exhausted |
| 2^22 | exhausted | checks |
| 2^23, chosen | checks | checks |

## Regressions

Every module was checked in its own process on 32-vCPU testboxes, all on the final
build. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_26_erasure_names/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,064 within 480 s, and 9 more with five jobs and a limit of 1,500 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

Four modules of agda-unimath ran out of memory next to 25 other checks and pass with
five jobs. `ModesMulti` of licata_hott passes with `--rewriting`, as recorded.

Two earlier builds lost recorded modules in agda-core, mech-type-theories, the graded type
theory, agda-categories and Equality. The decision lists the causes.

## Still open

`Locales/index` stops in `Locales/PatchIsStone` at 70:8, although `PatchIsStone` checks
alone within 8 seconds. `DomainTheory/Examples/Ordinals` spends its steps on reading back
solutions when it prunes and assigns metavariables.

## Counts

[Five modules](additions.txt) bring the [cumulative count](current.txt) of the 47
additional projects to **6,651 of 6,739** (98.69%), or 70.58% of all 9,424 files. The
[52 pinned projects](projects.tsv) reach 8,624 of 12,343 (69.87%).
