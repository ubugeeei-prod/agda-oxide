# Check for group references before inlining continuations

## Additional projects

The [previous 5,833](../2026_12_21_graded_type_theory_level_variables/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,834 of 9,424** (61.91%).

Graded Type Theory reaches 338 of 472. Before the [change](../../../decisions/2975_earlier_continuations.md)
the memory guard stopped Graded.Heap.Typed.Weakening near 4.55 GB
after 23 seconds. All [four modes](integration.tsv) now check its
[800 definitions](checks.txt) with default limits, one input,
one job and the pinned include roots. Agda 2.8.0 accepted the
[original source](sources.sha256) in ordinary package mode.

The combined release build passed lint and 1,693 named cases.
The adjacent termination example passed the Agda double check.
Calls in unchanged arguments, local definitions, implicit arguments
and continuations still fail termination checking. A separate example
with a discarded recursive argument is accepted by Agda but remains
rejected by both versions of this checker.

Alternating controls compare the isolated heap normalization build
at f0544b4d0 plus the pair changes with that build plus the new walk.
[Substitution](substitution.tsv) checked 154 definitions, median user
time 1.165 to 1.140 s and maximum RSS 202,768,384 to 201,850,880 bytes.
[Function-universe](function_universe.tsv) checked 1,495 definitions,
2.580 to 2.595 s and 270,057,472 to 270,303,232 bytes. An 18-level
inline continuation repeating the argument twice at each level
checked the same two definitions with 238,037,791 and 53,320,759
instructions respectively.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,792 / 12,343** cumulative
successes (63.13%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_graded_type_theory_level_variables/README.md#pinned-inventory)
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
| `agda_unimath` | 2684 | 3071 | 87.40% |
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
| `graded_type_theory` | 338 | 472 | 71.61% |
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
| `type_topology` | 837 | 1,035 | 80.87% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,834** | **9,424** | **61.91%** |
