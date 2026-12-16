# agda-unimath under per-module budgets

[Cumulative list](current.txt) · [Additions](additions.txt)

## Additional projects

The [previous 4,088](../2026_12_16_retained_calls_coverage/current.txt)
plus 128 agda-unimath paths bring the total to **4,216 of 9,424**
(44.74%). agda-unimath rises from 1,943 to **2,071 of 3,071**. These
modules checked once each import had a budget of its own
([decision 2284](../../../decisions/2284_per_module_step_budget.md)).
This is a partial sweep; the rest of the unchecked paths are still
running and will be recorded separately.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 17 | 101 | 16.83% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 2071 | 3071 | 67.44% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 31 | 75 | 41.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 298 | 472 | 63.14% |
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
| `mech_type_theories` | 61 | 227 | 26.87% |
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
| `type_topology` | 751 | 1035 | 72.56% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **4,216** | **9,424** | **44.74%** |

## Sweep

Three Blacksmith Testboxes with 32 vCPUs built a release `ag2o.exe` at
`1e8585a07` and checked the unchecked agda-unimath and TypeTopology paths
with `ag2o check --diagnostics compact --jobs 1 PATH`, eight at a time,
each under a 900-second limit. An earlier attempt with twenty at a time
was stopped by the runners' memory limit. Of the 238 results so far, 128
were accepted. The other agda-unimath results were 57 unsolved
metavariables, 51 exhausted budgets and two type mismatches.
`foundation/set-quotients` alone exhausts its budget and is imported by
most of the remaining modules.
