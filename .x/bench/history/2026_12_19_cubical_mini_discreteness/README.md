# Discreteness and path modules in Cubical Mini

## Additional projects

The [previous 5,146](../2026_12_19_cubical_mini_truncation_map/current.txt)
plus [these 9 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,155 of 9,424** (54.70%).

At `77315c32b`, the [frozen carrier](../../../decisions/2656_frozen_instance_carriers.md),
[constructor synonym](../../../decisions/2657_constructor_synonym_actions.md)
and [delayed field](../../../decisions/2659_overloaded_field_subjects.md)
changes let `Logic/Discreteness.agda` check along with eight downstream
modules. Cubical Mini reaches 259 of 546 files.

The [36 fresh processes](integration.tsv) gave identical [output](checks.txt)
across reference, cached, native and projection modes with the
release build, one job, default limits, compact diagnostics and the
manifest include root. Agda 2.8.0 checked the byte-identical
[sources](sources.sha256) under `--no-default-libraries` with the
library descriptor from an export of `fba95bc9622375fa5920851f13e7492f1adaf36e`.

The export used the upstream `GNUmakefile` preparation step for data
instances. Run `Everythings.hs gen-public` with every directory named
`Instances` under `src/Data`, passing names relative to `src`. The
[26 generated modules](generated.sha256) supply imports only. All
tracked files under `src` matched the checkout byte for byte. Only
tracked manifest paths contribute to the unchanged denominator.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,112 / 12,343** cumulative
successes (57.62%). The [previous counts](../2026_12_19_cubical_mini_truncation_map/README.md#pinned-inventory)
are unchanged outside Cubical Mini. This count spans multiple revisions.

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
| `mech_type_theories` | 221 | 227 | 97.36% |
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
| **All 47** | **5,155** | **9,424** | **54.70%** |
