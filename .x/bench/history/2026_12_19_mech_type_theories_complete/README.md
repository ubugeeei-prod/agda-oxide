# Complete cumulative coverage of mech_type_theories

## Additional projects

The [5,161 successes](current.txt) cover 54.76% of 9,424 paths.
All [5,155 previous paths](../2026_12_19_cubical_mini_discreteness/current.txt) are retained.

The [six new paths](additions.txt) complete mech_type_theories at
**227 / 227**. This brings 13 of the 47 additional projects and
15 of all 52 projects to full cumulative coverage. The project's
entries agree exactly with the tracked Agda files under its source root.

Agda 2.8.0 checked the project entry point and the Mint import tree
in a separate export. The [source hashes](sources.sha256) match that
export. Release checks used `cd9ad1cf8` plus the [projected record
index change](../../../decisions/2658_projected_record_indices.md)
in `88aefd09e`. Each path ran separately in [all four modes](integration.tsv)
with the two manifest roots and one job. The [outputs](checks.txt)
agree in every mode. The top-level README imports the subprojects
and declares no definitions of its own.

## Verification of the 15 complete projects

The release checker at `88aefd09e` checked every tracked source of
mech_type_theories as an entry point. The [227 rows](replay_88aefd09e.tsv)
record matching definition counts in all four modes. The check used one
job, compact diagnostics, the two manifest include roots and default
limits. Batches of up to 48 files reached the source byte limit four
times per mode. Fresh processes checked the 19 remaining files per
mode in groups of at most eight. Each row has exactly one successful
check per mode.

For the other 14 projects, a release build of `cd9ad1cf8` with the
projected index change in `88aefd09e` reproduced the
[1,571 rows](../2026_12_19_graded_examples/replay_bda975155.tsv)
byte for byte. These checks cover 1,798 distinct paths across the 15
projects. Replaying them adds no new paths to the cumulative inventory.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,118 / 12,343** cumulative
successes (57.67%). The [previous counts](../2026_12_19_cubical_mini_discreteness/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 41 | 73 | 56.16% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 132 | 139 | 94.96% |
| `agda_unimath` | 2409 | 3071 | 78.44% |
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
| `cubical_mini` | 259 | 546 | 47.44% |
| `equality` | 68 | 203 | 33.50% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 312 | 472 | 66.10% |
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
| `type_topology` | 799 | 1035 | 77.20% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,161** | **9,424** | **54.76%** |
