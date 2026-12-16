# Cubical Mini foundations and containers

[Decision 2181](../../../decisions/2181_opaque_quantities.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,758](../2026_12_16_glue_and_projected_maps/README.md)
plus 13 newly verified paths bring the total to **3,771 of 9,424** (40.01%).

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
| `cubical_mini` | 54 | 546 | 9.89% |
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
| **All 47** | **3,771** | **9,424** | **40.01%** |

## Verification

[Samples](samples.tsv) cover 13 distinct paths and 238 definitions per
mode at `b0d86133`. Cubical Mini reaches **54 of 546**. The four modes
agree on the definition count for each file. Use a fresh process for
each `ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include .x/fixtures/git/cubical_mini/src FILE`
with the library options and default limits. Each file also passed
Agda 2.8.0 with `--no-default-libraries` in an isolated project copy.

[Foundations.Base](../2026_12_16_reversed_path_types/README.md) accounts
for 124 definitions. Its [inner path](../2026_12_16_inner_path_reflection/README.md)
and [opaque path](../2026_12_16_sealed_path_eta/README.md) checks preserve
the endpoints. Changing the orientation of the path at line 679
makes both Agda and Ag2O reject it. Only the original counts.
The other 12 paths include Data.Container.Base, checked without disabling
fatal warnings. No partial result contributes to the total.
