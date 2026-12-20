# Check sections before pointwise equality proofs

## Additional projects

The [previous 6,002](../2026_12_21_interval_products_and_real_maps/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **6,004 of 9,424** (63.71%).

Equality reaches 89 of 203. A release at `7efd4a23d` with this change
checked [824 and 881 definitions](checks.txt) in [all four modes](integration.tsv).
Each direct run used one job, compact diagnostics and default limits.
Ordinary Agda 2.8.0 accepted both indexed Algebra roots with the
pinned library in 21.09 and 49.23 s.

The direct Algebra root previously left an implicit argument unsolved at
690:104. Tests cover both orientations of a pair section, application
through independent and dependent wrappers, incorrect endpoints,
mismatched functions and missing proofs. The 1,661-case regression run
and the two head target cases passed.

In [two ABBA rounds](controls.tsv) on Container/Indexed/M/Function,
A is the release at `5c825864a` and B adds this change. All eight
reference runs returned the same 1,130 definitions. Mean user CPU
increased from 12.345 to 12.9075 s and peak RSS increased from
396,607,488 to 411,467,776 bytes. This is a correctness change.
The machine was shared.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,963 / 12,343** cumulative
successes (64.51%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_interval_products_and_real_maps/README.md#pinned-inventory)
change only for `equality`. This count spans multiple revisions.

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
| `agda_unimath` | 2794 | 3071 | 90.98% |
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
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 89 | 203 | 43.84% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 351 | 472 | 74.36% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 92 | 94 | 97.87% |
| `mech_type_theories` | 227 | 227 | 100% |
| `miller` | 35 | 35 | 100% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 57 | 75 | 76.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 874 | 1,035 | 84.44% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,004** | **9,424** | **63.71%** |
