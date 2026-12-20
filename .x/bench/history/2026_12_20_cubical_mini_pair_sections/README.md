# Delay pair sections until the field family is known

## Additional projects

The [previous 5,678](../2026_12_20_unimath_connected_maps/current.txt) plus
[these 1 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,679 of 9,424** (60.26%).

Cubical Mini reaches **518 of 546**. The [change](../../../decisions/2894_dependent_pair_sections.md)
checks the 33 definitions of Data.Vec.Inductive.Operations.Properties.
It also [restores the vector predicate](regressions.tsv) (14 definitions)
and preserves Matrix (229) in upstream Cubical at `f92da774`. Both
regressions were already counted.

The [four evaluations](integration.tsv) agree on the [result](checks.txt)
using fresh release processes, one input, one job, compact diagnostics,
the manifest source root and default limits. Agda 2.8.0 accepted the
[same bytes](sources.sha256) with `--no-default-libraries -i src`
in a separate export of `fba95bc9622375fa5920851f13e7492f1adaf36e`.
The [26 generated imports](../2026_12_19_cubical_mini_list_transport/generated.sha256)
matched in both exports and supply no counted paths.

The [control](controls.tsv) used two ABBA blocks in reference mode
on Data.Fin.Computational.Closure (45 definitions) with A at
`e8107d1bb` and B with the change. Mean user time moved from 2.825
to 2.803 seconds. Maximum RSS rose from 184,320,000 to 184,549,376
bytes. Concurrent work limits timing comparisons.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,636 / 12,343** cumulative
successes (61.87%). 16 projects have a success for every path.
The [previous counts](../2026_12_20_unimath_connected_maps/README.md#pinned-inventory)
change only for `cubical_mini`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 48 | 73 | 65.75% |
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
| `cubical_mini` | 518 | 546 | 94.87% |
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
| **All 47** | **5,679** | **9,424** | **60.26%** |
