# Check the dependencies of closed record solutions

## agda-categories

The [previous 487](../2026_12_21_completed_record_builders/categories.txt) plus
[these 2 roots](additions.txt) bring the [cumulative count](categories.txt)
to **489 of 502** (97.41%).

The combined release at `ec16c4028` with this change checks
[422 and 17 definitions](checks.txt) in Diagram/Limit/Ran and
Diagram/Colimit/Lan in [all four modes](integration.tsv) with one
job, compact diagnostics and unchanged limits. Agda 2.8.0 with double
checking accepted the roots in 105.76 and 11.90 s. This is a fresh
check after the [earlier correction](../2026_12_17_deferred_calls/README.md#correction).
The prior step exhaustion on Ran consumed 103.17 user seconds.
Reference now uses 20.09 user seconds and 1,703,231,488 bytes peak RSS.

In [two ABBA sequences](controls.tsv), Diagram/Limit retained
441 definitions. Mean user time rose from 0.2275 s at `ec16c4028`
(A) to 0.235 s with the change (B). Peak RSS rose from 67,354,624 to
67,452,928 bytes. The reduced repeated-record example on the isolated
change at `5c825864a` kept 15 definitions. User time fell from
0.81 to 0.56 s and peak RSS rose from 86,228,992 to 88,014,848 bytes.

Lint, 1,538 native cases and five checkpoint cases passed. Symmetry
in Logrel-MLTT still checks 141 definitions. The companion Agda file
checks 18 definitions and models the dependency criterion.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,986 / 12,343** cumulative
successes (64.70%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_minimum_difference_and_multiplication/README.md#pinned-inventory)
change only for agda-categories. The [47 additional projects](current.txt)
retain 6,025 of 9,424 paths (63.93%).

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
| `agda_unimath` | 2809 | 3071 | 91.47% |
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
| `graded_type_theory` | 353 | 472 | 74.79% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 94 | 94 | 100% |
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
| `type_topology` | 875 | 1,035 | 84.54% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,025** | **9,424** | **63.93%** |
