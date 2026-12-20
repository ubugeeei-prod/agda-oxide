# Recover restricted goals after a constructor split

## Additional projects

The [previous 5,681](../2026_12_20_nested_rigid_splits/current.txt) plus
[these 3 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,684 of 9,424** (60.31%).

Cubical Mini reaches **521 of 546**. The [change](../../../decisions/2901_split_goal_families.md)
preserves the goal seen by a macro in Order.Constructions.Lex.
[Lex, Lex.Vec and String](checks.txt) check 255, 16 and 77 definitions.
Ordinal now reaches its own copattern at line 45 and remains uncounted.

All [four evaluations](integration.tsv) used separate release processes,
one source and one job at default limits. A [second replay](combined/integration.tsv)
after integrating e8c3fcc22 matched every count. Agda 2.8.0 accepted the
[same files](sources.sha256) using `--no-default-libraries -i src`
in a separate export of pin `fba95bc9622375fa5920851f13e7492f1adaf36e`.
The generated imports are unchanged and add no paths.

[Controls](controls.tsv) checked the 146 definitions in Structures.n-Type
twice in ABBA order, reference evaluator, one job. A is 991dea1fb
and B includes the reflection change. Mean user time rose from
2.455 to 2.470 seconds. Peak RSS fell from 171,098,112 to 170,524,672
bytes. Lint and 735 focused cases passed.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,641 / 12,343** cumulative
successes (61.91%). 16 projects have a success for every path.
The [previous counts](../2026_12_20_nested_rigid_splits/README.md#pinned-inventory)
change only for `cubical_mini`. This count spans multiple revisions.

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
| `agda_unimath` | 2636 | 3071 | 85.84% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 40 | 75 | 53.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 521 | 546 | 95.42% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 314 | 472 | 66.53% |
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
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 50 | 75 | 66.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 800 | 1,035 | 77.29% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,684** | **9,424** | **60.31%** |
