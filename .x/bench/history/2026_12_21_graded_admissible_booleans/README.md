# Verify admissibility of Booleans

## Additional projects

The [previous 6,409](../2026_12_21_graded_successor_reduction/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **6,410 of 9,424** (68.02%).

Graded Type Theory reaches 423 of 472. The release at
`456c62090` checked [1,061 definitions](checks.txt)
in `Definition.Typed.Consequences.Admissible.Bool` with
[all four evaluators](integration.tsv). Each run used one job,
compact diagnostics and the default checker limits.
Garbage collection used `OCAMLRUNPARAM=o=10`.

An earlier Agda attempt reached its 4,700 MiB heap limit
while checking the internal decision procedure. With that
[import checked](../2026_12_21_internal_decidability/README.md),
Agda 2.8.0 checked the [same source](sources.sha256) under
the project descriptors in 80.73 s. The heap cap for that
run was 6,100 MiB and peak RSS was 3,301,834,752 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,372 / 12,343** cumulative
successes (67.83%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_graded_successor_reduction/README.md#pinned-inventory)
change only for `graded_type_theory`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 27 | 101 | 26.73% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 3021 | 3071 | 98.37% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 52 | 75 | 69.33% |
| `cs410_14` | 16 | 48 | 33.33% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 93 | 404 | 23.02% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 99 | 203 | 48.77% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 423 | 472 | 89.62% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 94 | 94 | 100% |
| `mech_type_theories` | 227 | 227 | 100% |
| `miller` | 35 | 35 | 100% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 58 | 75 | 77.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 937 | 1,035 | 90.53% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,410** | **9,424** | **68.02%** |
