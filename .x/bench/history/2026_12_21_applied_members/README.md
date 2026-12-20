# Keep completed calls in specialized module signatures

## Additional projects

The [previous 5,803](../2026_12_21_graded_type_theory_weakening_conversion/current.txt) plus
[these 7 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,810 of 9,424** (61.65%).

The [specialization change](../../../decisions/2963_applied_members.md) brings
TypeTopology to 837 of 1,035. All seven [original roots](sources.sha256)
passed Agda 2.8.0 in ordinary package mode. The separate double check
still has the Naturals.Order limitation described in decision 2441.
Each [release check](integration.tsv) used one job, compact diagnostics,
the package descriptor and default budgets. All four modes produced
the [same results](checks.txt). The combined build includes the pending
reflection work and passed lint and 1,291 named cases.

[Alternating controls](controls.tsv) compare the same release checker
before and after specialization. Various.Dedekind checked 665 definitions
each time, mean user time 1.430 to 1.420 s and mean maximum RSS
159,694,848 to 158,769,152 bytes. Locales.PatchLocale checked 810 each
time, 2.930 to 2.815 s and 243,736,576 to 228,966,400 bytes. Both
comparisons ran under concurrent load.

Various.index still has an unsolved implicit in TrichotomousLeastElement.
The memory guard interrupted ExamplesCounterExamplesArticle. Neither
contributes to the increase.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,768 / 12,343** cumulative
successes (62.93%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_graded_type_theory_weakening_conversion/README.md#pinned-inventory)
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
| `graded_type_theory` | 325 | 472 | 68.86% |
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
| `type_topology` | 837 | 1,035 | 80.87% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,810** | **9,424** | **61.65%** |
