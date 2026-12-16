# Paths, accessibility and reflection in Cubical Mini

[Decision 2186](../../../decisions/2186_path_lambda_boundaries.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,771](../2026_12_16_mini_foundations/README.md)
plus 3 newly verified paths bring the total to **3,774 of 9,424** (40.05%).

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
| `cubical_mini` | 57 | 546 | 10.44% |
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
| **All 47** | **3,774** | **9,424** | **40.05%** |

## Verification

The [samples](samples.tsv) at `69cd74c0` cover 32 definitions per mode.
Use the [same command and library flags](../2026_12_16_mini_foundations/README.md#verification)
as for Foundations.Base. All three unmodified sources also passed
Agda 2.8.0. Cubical Mini reaches **57 of 546** through
[function carrier levels](../2026_12_16_function_carrier_levels/README.md),
[usage warnings](../2026_12_16_usage_spellings/README.md) and
[instance-selected paths](../2026_12_16_path_result_instances/README.md).

## Endpoint controls

The path lambda in `expression_systems_test.ml` checks under fatal
warnings. With `--double-check`, Agda 2.8.0 agrees with all four modes
on three positives (empty face, identical partial values and an explicit
absurd lambda inside a signature) and three negatives (a different
extension, a wrong right endpoint and an unsolved hole). One additional
case still fails only in Ag2O. Inferring the implicit partial element
of `primSubOut` from an absurd lambda leaves an open goal in an opaque
signature. This is a separate test for a known limitation.

Compare two successful controls before and after the boundary and warning
changes in reference mode, one job per process. The after build also
includes the instance-selected path change. Each run checked 128
definitions with identical output. These short runs show no reliable
elapsed-time gain.

| Build | Foundations.Base instructions | Meta.Effect.Base instructions | Total wall seconds | Peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| Before | 1,722,528,050 | 1,719,825,204 | 0.36 | 34,537,472 |
| After | 1,716,644,417 | 1,719,339,918 | 0.37 | 34,390,016 |
| After | 1,716,718,124 | 1,718,960,283 | 0.37 | 34,488,320 |
| Before | 1,716,918,584 | 1,720,082,375 | 0.36 | 34,471,936 |
