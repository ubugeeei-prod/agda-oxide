# Check empty, unit and universe introductions

## Additional projects

The [previous 5,860](../2026_12_21_metric_series/current.txt) plus
[these 3 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,863 of 9,424** (62.21%).

Graded Type Theory reaches 342 of 472 files. Empty, Unit and
Universe in Definition.LogicalRelation.Substitution.Introductions
passed [four modes](integration.tsv) with identical per-file
[definition counts](checks.txt). Each command used the release
checker with the production changes through c9bb517ae
(`cad300d678e1db7b4e896918924918f2a2d49e24cab8ce491917d696ca5e1365`),
one job and the default checking limits.

Agda 2.8.0 accepted the [same sources](sources.sha256) with the
pinned standard library and package options in ordinary mode.
The first run for Empty included checking Universe as a dependency
and took 1,224.39 s. The separate Universe and Unit commands reused
interfaces and took 20.96 and 35.93 s. An additional double check of
Empty was stopped during dependency checking under a smaller heap cap.
It supplies no acceptance result.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,821 / 12,343** cumulative
successes (63.36%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_metric_series/README.md#pinned-inventory)
change only for `graded_type_theory`. This count spans multiple revisions.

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
| `agda_unimath` | 2702 | 3071 | 87.98% |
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
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 342 | 472 | 72.46% |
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
| `type_topology` | 844 | 1,035 | 81.55% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,863** | **9,424** | **62.21%** |
