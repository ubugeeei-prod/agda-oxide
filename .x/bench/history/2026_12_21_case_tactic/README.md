# Check the standard library case tactic

## Additional projects

The [previous 6,170](../2026_12_21_unimath_triangular_numbers/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **6,171 of 9,424** (65.48%).

The standard library meta package reaches 58 of 75.
At `6d90ca8d1`, all [four evaluators](integration.tsv) check
[62 definitions](checks.txt) with one job, compact diagnostics
and default limits. Reference uses 5.78 s user and 368,181,248
bytes peak RSS.

Agda 2.8.0 checked this source with its ordinary flags in 25.48 s.
Its additional double check stops in the imported Functor.Core at
31. Separate [projection checks](../2026_12_21_generated_clause_fields/README.md)
and [reversible constructor inquiries](../2026_12_21_speculative_constructor_checks/README.md)
cover the two changes needed at Case.agda:56.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,132 / 12,343** cumulative
successes (65.88%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_unimath_triangular_numbers/README.md#pinned-inventory)
change only for `standard_library_meta`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 27 | 101 | 26.73% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2907 | 3071 | 94.66% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 52 | 75 | 69.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 90 | 203 | 44.33% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 357 | 472 | 75.64% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 94 | 94 | 100% |
| `mech_type_theories` | 227 | 227 | 100% |
| `miller` | 35 | 35 | 100% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 58 | 75 | 77.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 914 | 1,035 | 88.31% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,171** | **9,424** | **65.48%** |
