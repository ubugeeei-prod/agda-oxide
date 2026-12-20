# Check a recursive source type in partial composition

## Additional projects

The [previous 5,892](../2026_12_21_irrationals_and_ring_extensions/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,894 of 9,424** (62.54%).

TypeTopology reaches 857 of 1,035. Ordinary Agda 2.8.0 checked
[the two original modules](sources.sha256) in 9.86 s and 6.96 s.
The release at 5313518ac with this change checked [448 and 228
definitions](checks.txt) with [all four evaluators](integration.tsv)
using one job, compact diagnostics and the default limits. Both
reference counts agreed on the combined build with the indexed
pair and recursive constructor changes. Lint and 1,949 native
cases passed. The adjacent specification passed Agda with double
checking and the reference evaluator with 150 definitions.

The [ABBA comparison](controls.tsv) held the outputs constant.
Mean user CPU for Games.Discussion went from 3.475 to 3.495 s and
maximum RSS from 190,136,320 to 190,185,472 bytes. BrouwerCodes took
0.02 and 0.01 s, near timer resolution, with maximum RSS of
26,230,784 bytes in both builds.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,852 / 12,343** cumulative
successes (63.62%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_irrationals_and_ring_extensions/README.md#pinned-inventory)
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
| `agda_unimath` | 2713 | 3071 | 88.34% |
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
| `graded_type_theory` | 349 | 472 | 73.94% |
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
| `type_topology` | 857 | 1,035 | 82.80% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,894** | **9,424** | **62.54%** |
