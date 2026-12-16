# Cubical Mini univalence

[Decision 2208](../../../decisions/2208_partial_pair_conversion.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,787](../2026_12_16_meta_eta/README.md)
plus 1 newly verified path brings the total to **3,788 of 9,424** (40.20%).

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
| `cubical_mini` | 69 | 546 | 12.64% |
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
| **All 47** | **3,788** | **9,424** | **40.20%** |

## Verification

At 6707bc41 [all four modes](samples.tsv) checked **38 definitions** of
Foundations/Univalence.agda with one job, original options and default
budgets. Agda 2.8.0 also accepted the unchanged module. Cubical Mini
reaches **69 of 546**. Equiv/Properties still stops at line 33.

The reduced tests agree with Agda 2.8.0 with double checking. A partial
pair projecting its own loop succeeds. Substituting a different first
field, a constant loop or a reversed loop fails. The two orders of a
joined extent pass. Keeping only one wall fails in either direction.
The native unifier, metas, declarations, expression and elaboration
suites passed 703 cases and four differential groups.

## Comparison

[Fresh reference processes](comparison.tsv) checked the previous 68
Mini files with one job. A is 2b662c47. B includes the intervening
mixfix macro change and both conversion changes. All runs accepted
the same 1,230 definitions. The host was shared during these runs.

| Run | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 6.46 | 5.96 | 61,636,608 | 61,160,119,121 |
| B | 6.22 | 5.80 | 61,800,448 | 60,743,574,980 |
| B | 6.23 | 5.78 | 61,833,216 | 60,724,659,663 |
| A | 6.27 | 5.79 | 61,816,832 | 61,145,585,402 |

Mean user time fell by 1.45% and mean retired instructions by 0.68%.
Peak resident memory increased by 16,384 bytes.
