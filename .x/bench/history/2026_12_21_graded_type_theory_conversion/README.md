# Logical relation conversion in Graded Type Theory

## Additional projects

The [previous 5,698](../2026_12_21_graded_type_theory_irrelevance/current.txt)
plus [this path](additions.txt) bring the [cumulative count](current.txt)
to **5,699 of 9,424** (60.47%).

At `2530ceb2b`, the checker completed 2,127 definitions of
`Definition/LogicalRelation/Properties/Conversion.agda` after the
[irrelevance proof](../2026_12_21_graded_type_theory_irrelevance/README.md)
became available. The native sample overlapped other checks and took
63.01 seconds of wall time. These measurements record successful runs
under load. The dependent symmetry proof still stops at its reflexivity
pattern and stays outside this count.
Graded Type Theory reaches 317 of 472 files.

The [four evaluation modes](integration.tsv) produced identical
[output](checks.txt) for each file. Each release process used a single
input, one job, compact diagnostics, both manifest include roots and
the default limits.

Agda 2.8.0 accepted the [same sources](sources.sha256) under
`--no-default-libraries` with the pinned standard library registered
via `--library-file`. Each package used its own descriptor in a
separate export of the pinned revisions.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,656 / 12,343** cumulative
successes (62.03%). The [previous counts](../2026_12_21_graded_type_theory_irrelevance/README.md#pinned-inventory)
are unchanged outside Graded Type Theory. This count spans multiple revisions.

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
| `agda_unimath` | 2638 | 3071 | 85.90% |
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
| `graded_type_theory` | 317 | 472 | 67.16% |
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
| **All 47** | **5,699** | **9,424** | **60.47%** |
