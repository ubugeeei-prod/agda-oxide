# Infer module levels before a trailing parameter pattern

## Additional projects

The [previous 5,976](../2026_12_21_metric_and_extrema/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,977 of 9,424** (63.42%).

Equality reaches 87 of 203. Ordinary Agda 2.8.0 checked
Container.Indexed.M.Function in 39.68 s. The release at 49056df03
plus this change checked [1,130 definitions](checks.txt) in
[all four modes](integration.tsv) with one job, compact diagnostics
and default limits. The former first failure was on line 689 at the
level of the carrier in the module parameters.

The reduced module now accepts the second projection and rejects a
pair in its place, in agreement with Agda with double checking. The
plain prefixes without a pattern still check. A parameter shadowing
the level with a type still fails. Lint and 1,582 named cases passed.

The [control runs](controls.tsv) compare 49056df03 (A) and this
change (B) on Function-universe with 1,495 definitions. Mean user
time rose from 2.918 to 2.950 s. Maximum RSS fell from 278,020,096
to 277,659,648 bytes under concurrent load.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,935 / 12,343** cumulative
successes (64.29%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_metric_and_extrema/README.md#pinned-inventory)
change only for `equality`. This count spans multiple revisions.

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
| `agda_unimath` | 2774 | 3071 | 90.33% |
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
| **All 47** | **5,977** | **9,424** | **63.42%** |
