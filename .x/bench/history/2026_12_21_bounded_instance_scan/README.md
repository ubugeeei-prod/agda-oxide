# Bound the inspection of solved arguments in retained calls

## Additional projects

The [previous 5,708](../2026_12_21_rewrite_relations/current.txt) plus
[these 4 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,712 of 9,424** (60.61%).

TypeTopology reaches **804 of 1,035**. The
[bounded scan](../../../decisions/2922_bounded_instance_scan.md)
unblocks `OrdinalOfOrdinalsSuprema` and its importers `Taboos` and
`CompactnessOfSuprema`. With the parent build, the first module exhausted
the ordinary step budget. The [integrated runs](integration.tsv) also
repeat the earlier [Retracts result](../2026_12_20_completed_packages/README.md)
after an independent Agda check under the library options.

Agda 2.8.0 accepts all four [original paths](sources.sha256) with the
pinned library settings. The extra `--double-check` run fails in the
shared import `Naturals.Order` at line 59 on universe generalization,
as recorded in [decision 2441](../../../decisions/2441_field_levels.md).
The four release modes each agree on the [definition counts](checks.txt).
No checker limit changed.

All four modes still check the [28 definitions](pushouts.tsv) of the
previous Agda Unimath regression. The [ABBA control](controls.tsv)
compares 26f0a3838 and this change in reference mode with one job on
that same pushout module. Mean user time rose from 8.080 to 8.255 s.
Maximum RSS changed from 555,548,672 to 555,532,288 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,669 / 12,343** cumulative
successes (62.13%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_rewrite_relations/README.md#pinned-inventory)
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
| `agda_unimath` | 2642 | 3071 | 86.03% |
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
| `cubical_mini` | 532 | 546 | 97.44% |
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
| `standard_library_meta` | 52 | 75 | 69.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 804 | 1,035 | 77.68% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,712** | **9,424** | **60.61%** |
