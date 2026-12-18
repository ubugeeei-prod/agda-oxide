# Captured tactic goals in Agda Prelude

## Additional projects

The [5,073 successes](current.txt) cover 53.83% of 9,424 paths.
All [5,070 previous paths](../2026_12_19_graded_examples/current.txt) are retained.

[Recovering the goal head and variable aliases](../../../decisions/2617_captured_goals.md)
brings Agda Prelude to 130 of 139. Agda 2.8.0 accepted the
[same sources](sources.sha256) in a pinned export using
`--no-default-libraries -i src`. It reported RewritesNothing
in Tactic.Nat.Auto.Lemmas. [Fresh release processes](integration.tsv)
used one job, compact diagnostics, the package src root and default
limits. All four modes [checked the same definitions](checks.txt)
in Numeric.Nat.GCD.Properties, Numeric.Nat.LCM and its properties.

Reference output for the previous 127 paths, including the two
OpenImportAbstract warnings, matched d2657b9f5. The [alternating
controls](controls.tsv) used ad5e70035 and this change on
Tactic/Nat/Subtract/Lemmas.agda. Each checked 48 definitions.
Mean user CPU times were 0.5975 and 0.6 seconds at 0.01 second
resolution. Peak resident sizes were 77,266,944 and 77,316,096
bytes. Other checks ran concurrently.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,030 / 12,343** cumulative
successes (56.96%). The [previous counts](../2026_12_19_graded_examples/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 38 | 73 | 52.05% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 130 | 139 | 93.53% |
| `agda_unimath` | 2409 | 3071 | 78.44% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 39 | 75 | 52.00% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 190 | 546 | 34.80% |
| `equality` | 65 | 203 | 32.02% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 310 | 472 | 65.68% |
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
| `mech_type_theories` | 219 | 227 | 96.48% |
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
| `type_topology` | 799 | 1035 | 77.20% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,073** | **9,424** | **53.83%** |
