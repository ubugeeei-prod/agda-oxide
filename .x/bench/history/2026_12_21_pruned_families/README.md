# Recover dependent families under a sparse inverse

## Additional projects

The [previous 5,763](../2026_12_21_retry_obligations/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,764 of 9,424** (61.16%).

TypeTopology reaches **823 of 1,035**. Ordinary Agda 2.8.0
accepted the [pinned source](sources.sha256) in 2.83 s. The extra
`--double-check` failure in `Naturals.Order` remains as documented
in [decision 2441](../../../decisions/2441_field_levels.md).
On top of 777d40140, [all four modes](integration.tsv) agree on
[665 definitions](checks.txt). See the [scope checks](../../../decisions/2952_pruned_families.md).

The [alternating reference runs](controls.tsv) on
`TypeTopology.CompactTypes` returned 410 definitions each time.
A (777d40140) and B (with this change) used 0.8425 and 0.835 s mean
user time and 117,964,800 and 117,358,592 bytes maximum RSS.
In separate exploratory runs under concurrent load on different base
revisions (78c980aef versus 94d9ddfee with the change), mean user time
increased from 9.845 to 10.575 s on `Ordinals.AdditionProperties`
and from 2.645 to 2.790 s on `Locales.PatchLocale`. Those runs returned
533 and 810 definitions respectively. They do not isolate the change.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,722 / 12,343** cumulative
successes (62.56%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_retry_obligations/README.md#pinned-inventory)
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
| `agda_unimath` | 2650 | 3071 | 86.29% |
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
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 56 | 75 | 74.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 823 | 1,035 | 79.52% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,764** | **9,424** | **61.16%** |
