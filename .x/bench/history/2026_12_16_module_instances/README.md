# Module parameters, constructor arguments and inferred instances

[Decision 2129](../../../decisions/2129_module_instances.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,632](../2026_12_16_forwarded_methods/README.md)
plus 17 newly verified paths bring the total to **3,649 of 9,424** (38.72%).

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
| `agda_core` | 19 | 25 | 76.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1935 | 3071 | 63.01% |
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
| `cubical_mini` | 17 | 546 | 3.11% |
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
| `kitcat` | 26 | 360 | 7.22% |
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

[68 fresh checks](samples.tsv) cover 17 original roots and 296 definitions
per evaluator. Each used the manifest include paths, package options and
default limits with `check --jobs 1 --diagnostics compact --eval-mode MODE`.
Reference, cached, native and projection agree per file. Agda 2.8.0 accepted
all 17 independently. Re-export modules with no local definitions still
check their imports.

* The build for 12678b70 checked nine Kitcat modules, two Cubical Mini
  modules, three agda-unimath modules and Agda Core Converter.
  See [Kitcat pairs](../2026_12_16_kitcat_pairs/README.md),
  [instance scope](../2026_12_16_pattern_lambda_instances/README.md)
  and [solution universes](../../../decisions/2126_solution_universes.md).
* f7862fd4 checked Agda Core TypeCheck and its public entry point after
  resolving grouped constructor heads and recovering erased field types.
* Cubical Mini is a separate package. These paths do not change the
  upstream Cubical count.

## Module telescope controls

With warnings fatal, Agda 2.8.0 and all evaluators accept an instance
of a named postulate, a hidden function returning it and a pair of names
sharing that annotation. All reject a sort, an explicit function and
an explicit function under a hidden binder. The checker and warning
trigger suites pass.

Reference ABBA compared a build at 69f65070 with the module parameter
build. The input postulates A in Set and repeats 120 named modules with
an instance of `{X : Set} → A` and a local identity on A. Warnings stay
at their defaults so both builds check 121 definitions.

| Build | Wall s | User s | Peak bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.02 | 0.00 | 14483456 | 122134737 |
| B | 0.01 | 0.00 | 14286848 | 120390034 |
| B | 0.01 | 0.00 | 14286848 | 120414288 |
| A | 0.01 | 0.00 | 14516224 | 120542553 |

The interval includes unrelated typing changes. Timing is near the
timer resolution and does not establish a speedup.
