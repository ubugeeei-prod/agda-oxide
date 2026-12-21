# Preserve layout after explicit import separators

## Additional projects

The [previous 6,025](../2026_12_21_closed_record_dependencies/current.txt) plus
[these 4 paths](additions.txt) bring the [cumulative count](current.txt)
to **6,029 of 9,424** (63.97%).

Club reaches 52 of 75. The combined release on `c11dbe901` checks
[42, 101, 42 and 127 definitions](checks.txt) in the three exercises
and ML with [all four evaluators](integration.tsv), one job, compact
diagnostics and default limits. Ordinary Agda 2.8.0 accepted all four
with the same include roots.

Lint and 124 parser cases passed. The isolated change on `702862b80`
matched all [261 snapshots](snapshots.tsv) for 87 fixtures in chapters
2, 13 and 15. Agda with double checking agreed on seven accepted and
ten rejected layout examples.

In [two ABBA sequences](controls.tsv) on CCC/Examples/Setoid, the
baseline `702862b80` and the isolated change both checked eight
definitions with the same warnings. Median wall time changed from
0.150 to 0.140 s, median user time rose from 0.115 to 0.120 s and
peak RSS rose from 39,092,224 to 39,256,064 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,990 / 12,343** cumulative
successes (64.73%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_closed_record_dependencies/README.md#pinned-inventory)
change only for `club`. This count spans multiple revisions.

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
| `club` | 52 | 75 | 69.33% |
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
| **All 47** | **6,029** | **9,424** | **63.97%** |
