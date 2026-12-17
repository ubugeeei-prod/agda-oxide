# Checking every agda-core module

## Additional projects

The [previous 4,677](../2026_12_18_core_eta/current.txt) plus [the new checks](additions.txt)
bring the [cumulative count](current.txt) to **4,680 of 9,424** (49.66%).

The two projection modules and Tests complete agda-core after the
[recursive readback change](../../../decisions/2434_finite_recursive_readback.md).
The [full replay](replay.tsv) covers all 25 source files in all four modes.
All [outputs](replay.txt) agree across modes, and the [hashes](replay.sha256)
match the upstream export. Only three files are new to the cumulative set.
Eleven of the 47 additional projects now have complete coverage.

For each [source](sources.sha256), Agda 2.8.0 accepted an identical copy in a
separate export with `--no-default-libraries -l agda-core` and an explicit library file for
agda-core, scope and agda2hs-base. The optional `--double-check` run stopped
in `Haskell.Law.List`. Fresh release
processes at `d3daee1a2` produced [identical output](checks.txt) in reference,
cached, native and projection modes. Each [measurement](integration.tsv)
used `ag2o check --jobs 1 --eval-mode MODE --diagnostics compact` with
the agda-core, scope and agda2hs-base include roots, package flags and default per-module budget.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 17 | 101 | 16.83% |
| `agda_calf` | 36 | 73 | 49.32% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 109 | 139 | 78.42% |
| `agda_unimath` | 2406 | 3071 | 78.35% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 31 | 75 | 41.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 307 | 472 | 65.04% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 3 | 9 | 33.33% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 89 | 94 | 94.68% |
| `mech_type_theories` | 61 | 227 | 26.87% |
| `miller` | 16 | 35 | 45.71% |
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
| `type_topology` | 777 | 1035 | 75.07% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **4,680** | **9,424** | **49.66%** |
