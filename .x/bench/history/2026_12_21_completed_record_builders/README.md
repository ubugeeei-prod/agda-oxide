# Compare the arguments of completed record builders

## agda-categories

The [previous 486](../2026_12_21_record_module_aliases/categories.txt) plus
[this module](additions.txt) bring the [cumulative count](categories.txt)
to **487 of 502** (97.01%).

At be1cea454 with this change, SolutionSet checks
[335 definitions](checks.txt) in [four modes](integration.tsv) with one
job, compact diagnostics and default limits. The OCaml runtime used
`o=40` for the heap overhead target. Agda 2.8.0 with double checking
accepted the pinned source in 101.13 s. The earlier check ran out of
steps at line 96. An external memory guard stopped the separate
Complete.Properties run. The [correction for Ran](../2026_12_17_deferred_calls/README.md#correction)
still applies.

Lint and 1,584 named cases passed. The combined release rechecked both
UCinT modules, ComputationExperiments and the indexed container Function
module in reference mode. Logrel-MLTT Symmetry retained 141 definitions.
It took 34.55 user seconds and 761,364,480 bytes maximum RSS on
49056df03, then 25.56 s and 770,146,304 bytes on the combined build.
A broader trial had exhausted the budget on that file.

For [Function-universe](controls.tsv), 1,495 definitions checked in
each run. Mean user time rose from 2.965 s at be1cea454 (A) to
3.015 s with the change (B). Maximum RSS rose from 277,381,120 to
277,725,184 bytes. Concurrent load varied.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,942 / 12,343** cumulative
successes (64.34%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_signed_addition/README.md#pinned-inventory)
change only for agda-categories. The [47 additional projects](current.txt)
stay at 5,983 of 9,424. This count spans multiple revisions.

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
| `agda_unimath` | 2780 | 3071 | 90.52% |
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
| `equality` | 87 | 203 | 42.86% |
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
| `type_topology` | 872 | 1,035 | 84.25% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,983** | **9,424** | **63.49%** |
