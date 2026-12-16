# Cubical Mini equivalences

[Decision 2210](../../../decisions/2210_projected_instance_domains.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,788](../2026_12_16_mini_univalence/README.md)
plus 4 newly verified paths bring the total to **3,792 of 9,424** (40.24%).

## Coverage by project

Group the [unique checked paths](current.txt) by the fixture directory
under `.x/fixtures/git`. Totals use each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.
The counts are cumulative lower bounds. Zero means no verified path
in this list. It does not classify the cause of a failed or untried check.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 15 | 101 | 14.85% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1943 | 3071 | 63.27% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.63% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 25 | 75 | 33.33% |
| `cs410_14` | 2 | 48 | 4.17% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 73 | 546 | 13.37% |
| `equality` | 8 | 203 | 3.94% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 294 | 472 | 62.29% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 3 | 9 | 33.33% |
| `ial` | 66 | 91 | 72.53% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 88 | 94 | 93.62% |
| `mech_type_theories` | 60 | 227 | 26.43% |
| `miller` | 16 | 35 | 45.71% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 50 | 75 | 66.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 511 | 1035 | 49.37% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,792** | **9,424** | **40.24%** |

## Verification

[All four modes](samples.tsv) at 1caa5238 checked 127 definitions across
Equiv/Properties, Size/Base, Equiv/Groupoid and Equiv/Biinv. Each used a
fresh process, the original package options, one job and default budgets.
Agda 2.8.0 accepted all four unchanged files. Mini reaches **73 of 546**.

The five relevant native suites passed 562 named cases plus four
differential groups. The operator section and generalized notation each
have a positive and three negative controls covering an incorrect domain
or projection, missing evidence and ambiguity. Ordinary Agda agrees on
all eight verdicts. Its optional double check rejects the reduced
generalized positive during universe dependency analysis.

## Comparison

[Reference processes](comparison.tsv) at f9712b79 (A) and 1caa5238 (B)
agreed on all 69 previous roots and their 1,268 definitions.

| Run | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 7.43 | 6.27 | 62,488,576 | 66,073,264,187 |
| B | 6.81 | 6.31 | 62,226,432 | 66,064,935,604 |
| B | 6.76 | 6.29 | 62,308,352 | 66,052,155,427 |
| A | 6.73 | 6.22 | 62,488,576 | 66,063,330,450 |

Mean user time rose 0.88%. The change in retired instructions was
below 0.02%. Concurrent builds make elapsed time noisy.
