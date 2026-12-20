# Check the input of a nested application before splitting its witness

## Additional projects

The [previous 5,760](../2026_12_21_projected_constructor/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,761 of 9,424** (61.13%).

Club reaches **48 of 75**. Agda 2.8.0 with double checking
accepted the [original combinatory System T source](sources.sha256).
An unresolved implicit at 231:15 blocked this module. After the
[change](../../../decisions/2949_nested_witnesses.md) all [four modes](integration.tsv) check the same
[45 definitions](checks.txt). All seven new Henkin and Kripke roots
and Cubical Mini's list disjointness proof also still pass in all modes.

The [Kripke control](controls.tsv) checked 48 definitions in every run.
Mean user CPU was 0.165 s at a83afffb7 and 0.1675 s with this change.
Peak RSS moved from 56,033,280 to 56,098,816 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,719 / 12,343** cumulative
successes (62.54%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_projected_constructor/README.md#pinned-inventory)
change only for `club`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2648 | 3071 | 86.23% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 48 | 75 | 64.00% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 544 | 546 | 99.63% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 319 | 472 | 67.58% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 89 | 94 | 94.68% |
| `mech_type_theories` | 227 | 227 | 100% |
| `miller` | 35 | 35 | 100% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 56 | 75 | 74.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 822 | 1,035 | 79.42% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,761** | **9,424** | **61.13%** |
