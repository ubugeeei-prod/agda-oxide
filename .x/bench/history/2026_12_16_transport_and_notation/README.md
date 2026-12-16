# Transport, notation and local modules

[Decision 2167](../../../decisions/2167_transport_and_notation.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,720](../2026_12_16_kan_and_pushouts/README.md)
plus 15 newly verified paths bring the total to **3,735 of 9,424** (39.63%).

## Coverage by project

Group the [unique checked paths](current.txt) by the fixture directory
under `.x/fixtures/git`. Totals use each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.
The counts are cumulative lower bounds. Zero means no verified path
in this list. It does not classify the cause of a failed or untried check.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 15 | 101 | 14.85% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1943 | 3071 | 63.27% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.63% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 25 | 75 | 33.33% |
| `cs410_14` | 2 | 48 | 4.17% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 41 | 546 | 7.51% |
| `equality` | 8 | 203 | 3.94% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 294 | 472 | 62.29% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 3 | 9 | 33.33% |
| `ial` | 66 | 91 | 72.53% |
| `kitcat` | 74 | 360 | 20.56% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 88 | 94 | 93.62% |
| `mech_type_theories` | 60 | 227 | 26.43% |
| `miller` | 16 | 35 | 45.71% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 48 | 75 | 64.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 505 | 1035 | 48.79% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,735** | **9,424** | **39.63%** |

## Verification

At 22ffd27f, [60 fresh invocations](samples.tsv) checked 578 definitions
per mode. Run `check --jobs 1 --diagnostics compact --eval-mode MODE`
with the manifest includes, original library options and default budgets.
Agda 2.8.0 independently accepted each original.

* Kitcat gained 12 paths including the transport module, OneTwist, the
  explicit interchange examples and HCompU. Cubical Mini gained its
  Foundations.Notation entry point. The extra upstream double check
  still fails in Core.Sub and Prim.Extension respectively.
* CS410-17's Prelude and Equality's IO-monad also passed Agda's double
  check. Both tools report the obsolete NIL and CONS bindings in the
  Prelude as warnings.
* Core.Interval and Foundations.Notation have no local definitions.
  Their imports were checked in each process.
