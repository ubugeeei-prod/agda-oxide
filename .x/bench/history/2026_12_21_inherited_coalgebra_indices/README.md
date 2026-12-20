# Inherit an outer index after splitting a record

## Additional projects

The [previous 6,006](../2026_12_21_real_approximations_and_limits/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **6,007 of 9,424** (63.74%).

Equality reaches 90 of 203. The variant indexed coalgebra now checks
[831 definitions](checks.txt) in [all four modes](integration.tsv)
using one job, compact diagnostics and default limits. The release
is based on `7ad0bb3ee` with this change. Ordinary Agda 2.8.0
accepted the root in 18.39 s with the pinned library. Sixteen
reduced examples agree with Agda including captured indices, wrong
slots and unresolved implicit arguments.

The [ABBA controls](controls.tsv) use the previously counted indexed
coalgebra. All eight reference runs produced the same 776 definitions.
A is the release at `7ad0bb3ee` and B adds this change. Mean user CPU
increased from 11.2575 to 11.44 s and peak RSS changed from 381,632,512
to 381,583,360 bytes. The local audit and 1,077 cases passed. The
variant M/Codata importer still reports OptionError on its cubical
flag.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,966 / 12,343** cumulative
successes (64.54%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_real_approximations_and_limits/README.md#pinned-inventory)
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
| `agda_unimath` | 2796 | 3071 | 91.05% |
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
| `equality` | 90 | 203 | 44.33% |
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
| **All 47** | **6,007** | **9,424** | **63.74%** |
