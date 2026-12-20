# Check universe levels at both endpoints of a section

## Additional projects

The [previous 5,911](../2026_12_21_real_inequality/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,912 of 9,424** (62.73%).

TypeTopology reaches 861 of 1,035. Ordinary Agda 2.8.0 checked
[Ordinals.Hessenberg](sources.sha256) in 17.65 s. At 3a23de1c1
with this change, [all four evaluators](integration.tsv) checked
[484 definitions](checks.txt) using one job, compact diagnostics
and the default limits. Each evaluator also checked the 29
definitions in [Abstract Binding Trees](../2026_12_21_recursive_rewrite_heads/README.md).
Lint and 2,005 named native cases passed. The adjacent specification
passed Agda double checking and the reference evaluator (3 definitions).

The [ABBA comparison](controls.tsv) against 14212b8c6 checked
280 definitions of Games.Discussion each time. Mean user CPU went
from 3.1275 to 3.1000 s and maximum RSS from 189,644,800 to
191,037,440 bytes. In the [separate comparison](comparisons.tsv)
against f10608a55, mean user CPU rose from 9.71 to 9.77 s for
AdditionProperties and 0.795 to 0.800 s for FiniteHistoryDependentRelativeMonadic.
Both builds checked 533 and 172 definitions respectively.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,870 / 12,343** cumulative
successes (63.76%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_real_inequality/README.md#pinned-inventory)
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
| `agda_unimath` | 2726 | 3071 | 88.77% |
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
| `type_topology` | 861 | 1,035 | 83.19% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,912** | **9,424** | **62.73%** |
