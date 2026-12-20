# Open closed telescope prefixes without rebuilding intermediate domains

## Additional projects

The [previous 5,970](../2026_12_21_positive_real_order/current.txt) plus
[these 3 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,973 of 9,424** (63.38%).

TypeTopology reaches 872 of 1,035. Ordinary Agda 2.8.0 checked both
versions of UCinT and UsingFunExt.ComputationExperiments in 11.58,
9.77 and 2.61 s. The release at 18bc0ce18 plus this change checked
[54, 53 and 21 definitions](checks.txt) in [all four modes](integration.tsv)
with one job, compact diagnostics and default limits. Lint and 1,543
named cases passed. The Logrel-MLTT Symmetry control checked the same
141 definitions in 37.60 and 38.17 s before and after this change.

During isolated comparison the memory watchdog stopped all three
baseline checks after 4.10, 3.44 and 3.74 user seconds. Those runs are
incomplete. The candidate used 0.79, 0.81 and 0.79 user seconds and
less than 111 MB RSS per file. On [two Fan controls](controls.tsv),
UsingFunExt retained 84 definitions and UsingNotNotFunExt retained 86.
Mean user seconds and maximum RSS in bytes changed from 0.730 and
103,251,968 to 0.665 and 101,384,192 for the first and from 0.730 and
103,432,192 to 0.755 and 104,202,240 for the second. Concurrent load
varied. The reduced example rose from 1,164 to 1,166 steps. All 32
pairs of reduced checks agreed, including failures and resource limits.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,931 / 12,343** cumulative
successes (64.26%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_positive_real_order/README.md#pinned-inventory)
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
| `agda_unimath` | 2771 | 3071 | 90.23% |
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
| `equality` | 86 | 203 | 42.36% |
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
| **All 47** | **5,973** | **9,424** | **63.38%** |
