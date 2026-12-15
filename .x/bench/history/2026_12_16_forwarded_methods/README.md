# Forwarded methods and checked applications

[Decision 2125](../../../decisions/2125_method_displays.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,608](../2026_12_16_typed_quantities/README.md)
plus 24 newly verified paths bring the total to **3,632 of 9,424** (38.54%).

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
| `agda_core` | 16 | 25 | 64.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1932 | 3071 | 62.91% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.63% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 25 | 75 | 33.33% |
| `cs410_14` | 2 | 48 | 4.17% |
| `cs410_17` | 7 | 24 | 29.17% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 15 | 546 | 2.75% |
| `equality` | 5 | 203 | 2.46% |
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
| `kitcat` | 17 | 360 | 4.72% |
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
| `type_topology` | 505 | 1035 | 48.79% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,569** | **9,424** | **37.87%** |

## Verification

All 24 sources passed Agda 2.8.0 and the four evaluators. The
[96 Ag2O runs](samples.tsv) used a fresh process per file and mode,
`check --jobs 1 --diagnostics compact --eval-mode MODE`, manifest
include paths and default limits. Definition counts agree in all
four modes and sum to 1,284 per mode.

The first 12 paths in the sample order use the forwarded method
and inferred binder changes over `367ef671`. The remaining 12 use
`a39ddcb6` with the pattern and directive changes from `8404e71e`.
The sample order follows the checks within each project.

- Cubical Mini reaches 15/546 with two new notation modules.
- Kitcat reaches 17/360 with 14 additions including
  [Core.Type](../2026_12_16_record_pragmas/README.md).
- TypeTopology reaches 505/1,035 with four
  [relation checks](../2026_12_16_reindexed_relations/README.md).
- Standard-library-meta reaches 48/75 with three
  [reflection checks](../2026_12_16_reflection_contexts/README.md).
  Agda's extra double check still fails in the existing
  Class.Functor.Core dependency. Ordinary package checks pass.
- Agda Core reaches 16/25 with
  [Rules.Typing](../2026_12_16_split_generalized_parameters/README.md).
