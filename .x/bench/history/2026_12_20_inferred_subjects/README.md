# Infer an action subject before its local argument

## Additional projects

The [previous 5,685](../2026_12_20_graded_interval/current.txt) plus
[these 4 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,689 of 9,424** (60.37%).

Cubical Mini advances from 521 to **525 of 546** files. The
[subject inference change](../../../decisions/2904_inferred_subjects.md)
allows the inverse maps in Nat and Ordinal to determine the action.
Fin and Height also complete. Agda 2.8.0 accepted the four unchanged
[inputs](sources.sha256) with the project descriptor and
`--no-default-libraries -i src`. The [Ag2O results](checks.txt)
agree in [all four evaluators](integration.tsv) with one job and the
pinned include roots. Ten other files still reach an unresolved
implicit argument in Data.List.Operations.Properties at line 502.

The [controls](controls.tsv) check Order.Constructions.Lex (255
definitions) with the release reference evaluator. A uses the
production code at `6f1f5e2b2` and B adds the subject inference change.
Across two ABBA rounds with concurrent builds, mean user time was
9.225 s and 9.008 s. Maximum peak RSS rose from 429064192 to
430227456 bytes. The timing spread precludes a speed claim.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,646 / 12,343** cumulative
successes (61.95%). 16 projects have a success for every path.
The [previous counts](../2026_12_20_graded_interval/README.md#pinned-inventory)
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
| `cubical_mini` | 525 | 546 | 96.15% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 315 | 472 | 66.74% |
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
| **All 47** | **5,689** | **9,424** | **60.37%** |
