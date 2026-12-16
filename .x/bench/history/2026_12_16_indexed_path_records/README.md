# Indexed path records in Cubical Mini

[Decision 2192](../../../decisions/2192_indexed_path_records.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,777](../2026_12_16_mini_equivalence/README.md)
plus 2 newly verified paths bring the total to **3,779 of 9,424** (40.10%).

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
| `cubical_mini` | 62 | 546 | 11.36% |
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
| `standard_library_meta` | 48 | 75 | 64.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 511 | 1035 | 49.37% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,779** | **9,424** | **40.10%** |

## Verification

At 6b5fd7b0, [all four modes](samples.tsv) checked Data/Unit/Base
(11 definitions) and Meta/Literals/FromString (3) using the
[Mini procedure](../2026_12_16_mini_foundations/README.md#verification).
Agda 2.8.0 accepted both original files. Mini reaches **62 of 546**.
Agda with double checking and all Ag2O modes agreed on five positive
and four negative controls. The head order, head application, heads
and expression suites passed along with both differential groups.

## Cost

Fresh OxCaml 5.4.0+ox processes, reference evaluation, one job and
the same package flags, in ABBA order from ba141762 to 6b5fd7b0.
Both versions checked 56 definitions in Equiv.Base and 60 in HLevel.Base.

| Module | Version | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | --- | --- | --- | --- | --- |
| Equiv.Base | Before | 0.23 / 0.23 | 0.22 / 0.22 | 37273600 / 37371904 | 2143919955 / 2142567108 |
| Equiv.Base | After | 0.23 / 0.23 | 0.22 / 0.22 | 37273600 / 37355520 | 2142409979 / 2142709559 |
| HLevel.Base | Before | 0.21 / 0.21 | 0.20 / 0.20 | 35717120 / 35635200 | 2003909939 / 2003855542 |
| HLevel.Base | After | 0.21 / 0.21 | 0.20 / 0.21 | 35520512 / 35471360 | 2003692297 / 2003719651 |

Wall times tied at timer precision. The earlier failure on Unit.Base
is excluded from this comparison.
