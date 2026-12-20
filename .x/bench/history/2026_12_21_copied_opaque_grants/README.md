# Preserve the original opaque block through module copies

## Additional projects

The [previous 5,876](../2026_12_21_constant_pair_index/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,877 of 9,424** (62.36%).

Graded Type Theory reaches 348 of 472. The [original module](sources.sha256)
Graded.Has-box-cong.Equivalent previously failed at 878:75. Agda 2.8.0
accepted it in ordinary mode in 465.26 s with 4,997,447,680 bytes maximum
RSS. The release build of e8dcdd7c0 with this change checked
[2,787 definitions](checks.txt) in [all modes](integration.tsv) with
one job, compact diagnostics, the default budgets and the OCaml runtime
setting `o=60`. A combined reference run with the constant field change
agreed. The combined native run passed 1,895 cases.

On Definition/Untyped/Erased.agda, [eight runs](controls.tsv) of the
reference evaluator each checked 776 definitions. Median user CPU
went from 7.155 s to 6.900 s. Maximum RSS went from 544,227,328 to
544,636,928 bytes. Both builds used the same runtime setting.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,835 / 12,343** cumulative
successes (63.48%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_constant_pair_index/README.md#pinned-inventory)
change only for `graded_type_theory`. This count spans multiple revisions.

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
| `agda_unimath` | 2707 | 3071 | 88.15% |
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
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 348 | 472 | 73.73% |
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
| `standard_library_meta` | 57 | 75 | 76.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 847 | 1,035 | 81.84% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,877** | **9,424** | **62.36%** |
