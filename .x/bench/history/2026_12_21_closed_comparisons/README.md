# Reuse completed calls during one closed comparison

## Additional projects

The [previous 5,795](../2026_12_21_graded_type_theory_reduction_properties/current.txt) plus
[these 6 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,801 of 9,424** (61.56%).

TypeTopology reaches 830 of 1,035 files. Negation exhausted the step
budget before the [change](../../../decisions/2962_closed_comparisons.md). Each new
[source](sources.sha256) passed all [four modes](integration.tsv) with
identical [output](checks.txt), default limits, compact diagnostics and
one job. Agda 2.8.0 accepted them in ordinary package mode. The separate
double check still stops in Naturals.Order as in decision 2441.

[Eight alternating runs](controls.tsv) of TypeTopology.CompactTypes
checked 410 definitions each. A and B used the same release build
inputs at 3dca91e3e with pending reflection changes, B adding the
inspection table. Mean user time increased from 0.8875 to 0.9000 s,
maximum RSS from 116,719,616 to 117,407,744 bytes. [Separate
controls](isolated.tsv) checked 45 and 810 definitions every time.
Mean user time rose 1.66% on Addition and 4.08% on PatchLocale.
These concurrent runs show a cost on the controls. The benefit is
completing the new files within the existing limits.

The combined build at f0544b4d0 also checked Negation in reference
mode, passed the lint alias and passed 1,664 named native cases.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,759 / 12,343** cumulative
successes (62.86%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_graded_type_theory_reduction_properties/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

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
| `agda_unimath` | 2676 | 3071 | 87.14% |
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
| `cubical_mini` | 544 | 546 | 99.63% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 323 | 472 | 68.43% |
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
| `standard_library_meta` | 56 | 75 | 74.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 830 | 1,035 | 80.19% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,801** | **9,424** | **61.56%** |
