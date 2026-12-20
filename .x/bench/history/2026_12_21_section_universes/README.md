# Infer a section universe from its join and two record endpoints

## Additional projects

The [previous 5,720](../2026_12_21_quotient_functoriality/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,722 of 9,424** (60.72%).

TypeTopology reaches **806 of 1,035**. Agda 2.8.0 accepted both
[pinned inputs](sources.sha256) in ordinary mode. Its extra double check
of the import graph fails in Naturals.Order as in
[decision 2441](../../../decisions/2441_field_levels.md).
The [change](../../../decisions/2928_section_universes.md) recovers
[533 and 346 definitions](checks.txt) in [all four modes](integration.tsv).

On Ordinals.Arithmetic all [eight controls](controls.tsv) retained
39 definitions. A (fd2594f24) averaged 1.015 seconds of user CPU and
B (this change) 1.030 seconds, a 1.5% increase on the shared host.
Maximum RSS was 131,989,504 and 131,432,448 bytes respectively.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,679 / 12,343** cumulative
successes (62.21%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_quotient_functoriality/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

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
| `agda_unimath` | 2644 | 3071 | 86.10% |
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
| `standard_library_meta` | 54 | 75 | 72.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 806 | 1,035 | 77.87% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,722** | **9,424** | **60.72%** |
