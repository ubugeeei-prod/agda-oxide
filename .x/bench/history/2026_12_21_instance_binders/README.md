# Recover the hidden binders of solved instance families

## Additional projects

The [previous 5,729](../2026_12_21_discarded_arguments/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,730 of 9,424** (60.80%).

Cubical Mini reaches **537 of 546**. Agda 2.8.0 accepted
the [same unital magma category](sources.sha256). The
[change](../../../decisions/2936_instance_binders.md) checks
[89 definitions](checks.txt) in [all four modes](integration.tsv).
Constrs, Extra and ReduceDec retained 14, 81 and 35 definitions
respectively in every mode.

The [ABBA controls](controls.tsv) on Order.Constructions.Nat
retained 63 definitions. Mean user CPU was 11.10 seconds for A
(ce39a775e) and 10.99 seconds for B (this change). Peak RSS was
428,392,448 and 428,228,608 bytes respectively.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,687 / 12,343** cumulative
successes (62.28%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_discarded_arguments/README.md#pinned-inventory)
change only for `cubical_mini`. This count spans multiple revisions.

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
| `cubical_mini` | 537 | 546 | 98.35% |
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
| `standard_library_meta` | 56 | 75 | 74.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 810 | 1,035 | 78.26% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,730** | **9,424** | **60.80%** |
