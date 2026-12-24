# Pass the free fields of partly fixed records

[Decision 3864](../../../decisions/3864_fields_of_fixed_records.md). Release
builds on 32-vCPU testboxes, one job per process and the default step budget.
The base is `ec3b6fb70`.

Three modules of graded-type-theory under
`Graded/Erasure/LogicalRelation/Fundamental` now check. The times are wall times
with 16 modules running side by side:

| Module | Base | Now |
| --- | --- | ---: |
| `Identity` | 112:18, unsolved | 77 s |
| `Unit` | unsolved | 77 s |
| `Quotient` | unsolved | 78 s |

`Pi-Sigma`, the other part of the lemma that still fails, stops at 148:68.

## Regressions

Every module was checked in its own process. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini, 546 recorded | 545 pass with both builds |
| Cubical Categorical Logic, 93 recorded | 91 pass with both builds |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,053 pass with both builds within 200 s and 16 GB |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories, 501 recorded | all pass |

The three exceptions come from the setup. The `README` of Cubical Mini needs
generated `Everything` files, of which only those for `Instances` were
generated. The other project was checked against upstream Cubical, which already
defines names that `Categories/More` and `Foundations/HLevels/More` add.

The upstream Cubical modules that pass took 16,386 s in total, and 16,823 s with
the base. The two runs were on different testboxes.

## Counts

[Three modules](additions.txt) bring the [cumulative count](current.txt) of the
47 additional projects to **6,585 of 6,760** (97.41%), or 69.87% of all 9,424
files. graded-type-theory reaches 443 of 472. The [52 pinned
projects](projects.tsv) reach 8,558 of 12,343 (69.33%).
