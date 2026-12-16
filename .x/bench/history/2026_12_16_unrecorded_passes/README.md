# Passes missing from the recorded list

[Cumulative list](current.txt) · [Additions](additions.txt)

## Additional projects

A corpus sweep of 19 additional projects found 22 accepted paths that
the [previous 3,825](../2026_12_16_pruning_images/current.txt) did not
contain. The new total is **3,847 of 9,424** (40.82%). Thirteen are
CS410 2014 exercises and preludes, six are club's simply typed lambda
calculus lecture, two are abstract-binding-trees modules and one is a
mech-type-theories totality proof.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 17 | 101 | 16.83% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1943 | 3071 | 63.27% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 31 | 75 | 41.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 297 | 472 | 62.92% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 3 | 9 | 33.33% |
| `ial` | 66 | 91 | 72.53% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 88 | 94 | 93.62% |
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
| `type_topology` | 511 | 1035 | 49.37% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,847** | **9,424** | **40.82%** |

## Sweep

Build `ag2o.exe` in the release profile at `03757bcd5` and copy it out of
the build tree, so a rebuild cannot change the binary mid-run. Run
`bench.exe corpus BINARY --jobs 6` with one `--fixture` for each of
abstract_binding_trees, agda_calf, aopa, cart_cube, categories, club,
cs410_14, cs410_17, from_nothing, generic_syntax, hott_game, hott_intro,
hott_intro_agda, hott_uf, miller, schmitty, agda_prelude,
mech_type_theories and logrel_mltt. The host was shared with other
checks, and 102 checks reached the collector's time limit. Those
include paths already in the list. A timeout does not remove a path.

Seven recorded paths were rejected in this sweep. In cart_cube,
`Interval.agda` and `Cofibs.agda` stop at an infective import of `Lib`.
In mech-type-theories, `Layered/Presheaf.agda`, `CLayered/Presheaf.agda`
and `Unbox/Presheaf.agda` stop at unsolved constraints, and the two
README modules that import them stop at the same point. They stay
counted here, and their causes are open.
