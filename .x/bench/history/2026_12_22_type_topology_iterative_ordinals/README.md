# Check iterative ordinals and their importers

## Additional projects

The [previous 6,477](../2026_12_22_type_topology_sierpinski_patch/current.txt) plus
[these 4 paths](additions.txt) bring the [cumulative count](current.txt)
to **6,481 of 9,424** (68.77%).

TypeTopology reaches 981 of 1,035. The release at `f1c168659`
checked the [same sources](sources.sha256) as Agda 2.8.0 with
[matching definition counts](checks.txt) across the four ag2o evaluators.
The [runs](integration.tsv) used one job, compact diagnostics, default
limits and `OCAMLRUNPARAM=o=25` for garbage collection. Agda used
the pinned project descriptor and previously checked imports.

| Module | ag2o definitions | Agda wall time (s) |
| --- | ---: | ---: |
| `Iterative.Ordinals` | 399 | 5.19 |
| `Iterative.Finite` | 236 | 4.63 |
| `Iterative.Ordinals-Addendum` | 505 | 4.02 |
| `Iterative.index` | 0 | 4.35 |

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,443 / 12,343** cumulative
successes (68.40%). 18 projects have a success for every path.
The [previous counts](../2026_12_22_type_topology_sierpinski_patch/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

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
| `agda_unimath` | 3025 | 3071 | 98.50% |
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
| `equality` | 107 | 203 | 52.71% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 438 | 472 | 92.80% |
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
| `type_topology` | 981 | 1,035 | 94.78% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,481** | **9,424** | **68.77%** |
