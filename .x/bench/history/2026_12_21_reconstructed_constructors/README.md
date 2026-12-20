# Reconstruct checked constructor parameters for tactics

## Additional projects

The [previous 5,727](../2026_12_21_underlying_trees/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,728 of 9,424** (60.78%).

Standard Library Meta reaches **55 of 75**. Agda 2.8.0 accepts
the [original Tactic.Constrs](sources.sha256). The [change](../../../decisions/2933_reconstructed_constructors.md)
checks [14 definitions](checks.txt) in [four modes](integration.tsv).
Tactic.Extra kept all 81 definitions in every mode.

The [ABBA controls](controls.tsv) on Tactic.Extra compare A (afbe5daa1)
with B (this change). Mean user CPU increased 2.8%, from 5.075 to
5.218 seconds. Peak RSS fell from 352,075,776 to 351,191,040 bytes.
The isolated run also showed a median user CPU increase from 4.725 to
4.930 seconds. Both runs shared the host with other builds.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,685 / 12,343** cumulative
successes (62.26%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_underlying_trees/README.md#pinned-inventory)
change only for `standard_library_meta`. This count spans multiple revisions.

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
| `agda_unimath` | 2645 | 3071 | 86.13% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 40 | 75 | 53.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 536 | 546 | 98.17% |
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
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 55 | 75 | 73.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 810 | 1,035 | 78.26% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,728** | **9,424** | **60.78%** |
