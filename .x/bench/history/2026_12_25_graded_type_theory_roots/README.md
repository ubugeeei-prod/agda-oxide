# Five causes that stopped graded-type-theory

Release builds on 32-vCPU testboxes, one job per process and the default step
budget. The base is `1e8dcb16b`.

- [Leave a constructor that a match fixed ambiguous](../../../decisions/3865_constructors_a_match_fixed.md)
- [Name generalized variables after the variables that need them](../../../decisions/3866_generalized_variables_of_variables.md)
- [Keep instance fields when a record module is copied](../../../decisions/3867_instance_fields_of_copied_records.md)
- [Keep the outer parameters of submodules under a public open](../../../decisions/3868_submodules_under_a_public_open.md)
- [Ignore datatype parameters that no constructor mentions](../../../decisions/3869_unused_datatype_parameters.md)

Eleven more modules under `Graded` check. The times are wall times with about 30
modules running side by side:

| Module | Time |
| --- | ---: |
| `Erasure/Consequences/Identity` | 205 s |
| `Erasure/Consequences/Non-interference` | 119 s |
| `Erasure/Consequences/Resurrectable` | 190 s |
| `Erasure/Consequences/Soundness` | 118 s |
| `Erasure/Consequences/Soundness/Erased-matches` | 137 s |
| `Erasure/Examples` | 155 s |
| `Erasure/LogicalRelation/Fundamental` | 119 s |
| `Erasure/LogicalRelation/Fundamental/Counterexample` | 114 s |
| `Erasure/LogicalRelation/Fundamental/Pi-Sigma` | 95 s |
| `Has-box-cong/Definable` | 240 s |
| `Neutral` | 109 s |

The other 16 files of the project that we checked stop at three places:

- `Definition/Typed/Consequences/Admissible/List` exceeds the step budget at
  504:7. It checks in 223 s with `--max-steps 200000000`.
- `Graded/Heap/Typed/Reduction` stops at 413:23 on an ambiguous constructor. Ten
  more files import it.
- `Graded/Modify-box-cong-or-J/Configuration` stops at 745:15 on an instance. Two more
  files import it.

`Everything` imports all of them.

## Regressions

Every module was checked in its own process. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini, 546 recorded | the same 545 pass as with the base |
| Cubical Categorical Logic, 93 recorded | the same 91 pass as with the base |
| Upstream Cubical `f92da774`, 1,257 files | 1,055 pass within 200 s and 16 GB: the 1,053 of the [previous measurement](../2026_12_25_fields_of_fixed_records/README.md#regressions), `Localisation/Base` and `Determinant/Adjugate` |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories, 501 recorded | all pass |

The setup explains the three exceptions in the two Cubical projects, as in the
[previous measurement](../2026_12_25_fields_of_fixed_records/README.md#regressions).
`ModesMulti` in licata-hott passes with `--rewriting`, which the corpus runner does
not give it.

## Counts

[Eleven modules](additions.txt) bring the [cumulative count](current.txt) of the
47 additional projects to **6,596 of 6,760** (97.57%), or 69.99% of all 9,424
files. graded-type-theory reaches 454 of 472. The [52 pinned
projects](projects.tsv) reach 8,569 of 12,343 (69.42%).
