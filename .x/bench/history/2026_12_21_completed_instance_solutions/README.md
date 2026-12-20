# Retain completed instance names in local types and solutions

## Additional projects

The [previous 5,990](../2026_12_21_nonnegative_metric_and_complex_addition/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,992 of 9,424** (63.58%).

Logrel-MLTT reaches 91 of 94 cumulative successes. Ordinary Agda
2.8.0 checked Completeness and Typed.Decidable in 132.50 and 10.86 s.
Two releases with identical production sources at 1c8ea9378 plus this
change checked [13 and 2 definitions](checks.txt) in
[all four modes](integration.tsv), one job, compact diagnostics and
default limits. The reference run and the other modes used separate
build directories. Before the change Completeness exhausted the step
budget after 42.41 user seconds. Lint and 1,658 named cases passed.

FullReduction is a historical success. Separate runs before and after
this change exhausted the default step budget in 35.29 and 35.78 user
seconds. A grouped replay of the 94 roots stopped at line 176 in that
file. Canonicity and the umbrella module depend on it. The README
imports Completeness and Typed.Decidable separately.

The [controls](controls.tsv) compare 1c8ea9378 (a) with the change (b).
Typed.EqRelInstance retained one definition. Mean user time changed
from 1.215 to 1.210 s and maximum RSS from 172,163,072 to 172,097,536
bytes. A generated module repeated 768 functions unpacking a dependent
pair from a nine-field instance and passing both components to a
second function. Both builds checked 3,098 definitions. Mean retired
instructions fell from 437.6 to 390.5 million, peak RSS from 31,604,736
to 30,064,640 bytes and mean user time rose from 0.040 to 0.045 s.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,951 / 12,343** cumulative
successes (64.42%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_nonnegative_metric_and_complex_addition/README.md#pinned-inventory)
change only for `logrel_mltt`. This count spans multiple revisions.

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
| `type_topology` | 872 | 1,035 | 84.25% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,992** | **9,424** | **63.58%** |
