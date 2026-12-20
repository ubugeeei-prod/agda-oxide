# Reflect checked domains and infer fresh types in speculative actions

## Additional projects

The [previous 5,702](../2026_12_21_inverse_laws/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,703 of 9,424** (60.52%).

Standard Library Meta reaches **51 of 75**. The
[interpreter](../../../decisions/2913_inferred_trial_types.md) checks
[76 definitions](checks.txt) in `Tactic/Try.agda` with
[all four evaluators](integration.tsv) and one job.
Agda 2.8.0 accepts the [same source](sources.sha256) under the pinned
package settings. A separate run with the extra `--double-check` flag
fails in the dependency `Class/Functor/Core.agda` at 31.32 during
generalization. The two local reflection proofs pass that extra check.

The [control](controls.tsv) checks all 13 definitions in `Tactic/Eta.agda`
with the reference evaluator in release builds. A is 6f1f5e2b2 with
the lambda instance change from f662fbeca. B adds this interpreter
change. Median user time went from 4.675 to 4.620 seconds and maximum
RSS from 352,239,616 to 351,666,176 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,660 / 12,343** cumulative
successes (62.06%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_inverse_laws/README.md#pinned-inventory)
change only for `standard_library_meta`. This count spans multiple revisions.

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
| `agda_unimath` | 2639 | 3071 | 85.93% |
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
| `cubical_mini` | 531 | 546 | 97.25% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 319 | 472 | 67.58% |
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
| `standard_library_meta` | 51 | 75 | 68.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 800 | 1,035 | 77.29% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,703** | **9,424** | **60.52%** |
