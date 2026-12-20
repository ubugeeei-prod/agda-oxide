# Reuse successful call inspections at the same binder level

## Additional projects

The [previous 5,992](../2026_12_21_completed_instance_solutions/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,994 of 9,424** (63.60%).

TypeTopology reaches 874 of 1,035. The release at 151087ca8 plus
this change checked UCinHAOmega and the UsingFunExt index in
[all four modes](integration.tsv) using one job, compact diagnostics
and default limits. The [index](checks.txt) checks its imports and
declares no local definitions. Ordinary Agda 2.8.0 accepted both
in 2.60 and 9.88 s. Both used to exhaust the checking budget.

Lint and 1,659 named cases passed. The combined build rechecked both
UCinT modules, ComputationExperiments, Logrel-MLTT Completeness and
Symmetry in reference mode. The separate FullReduction control still
exhausted its budget.

The [controls](controls.tsv) compare 49056df03 with this change
in isolation. UsingFunExt.UCinT kept 54 definitions. Mean user time
rose from 0.690 to 0.770 s and peak RSS fell from 108,593,152 to
108,576,768 bytes. ComputationExperiments kept 21 definitions. Mean
user time fell from 0.785 to 0.775 s and peak RSS from 108,658,688 to
108,347,392 bytes under concurrent load.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,953 / 12,343** cumulative
successes (64.43%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_completed_instance_solutions/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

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
| `agda_unimath` | 2787 | 3071 | 90.75% |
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
| `logrel_mltt` | 91 | 94 | 96.81% |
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
| **All 47** | **5,994** | **9,424** | **63.60%** |
