# Kitcat Kan operations and pushouts

[Decision 2159](../../../decisions/2159_kan_and_pushouts.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,712](../2026_12_16_cubical_mini_families/README.md)
plus 8 newly verified paths bring the total to **3,720 of 9,424** (39.47%).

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
| `cs410_17` | 7 | 24 | 29.17% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 40 | 546 | 7.33% |
| `equality` | 7 | 203 | 3.45% |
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
| `kitcat` | 62 | 360 | 17.22% |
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
| **All 47** | **3,720** | **9,424** | **39.47%** |

## Verification

[32 fresh invocations](samples.tsv) at 4d08f53a checked 211 definitions
per evaluation mode. Run `check --jobs 1 --diagnostics compact --eval-mode MODE`
on each original with the manifest include root and default budgets.
Agda 2.8.0 accepted all eight files with the original library flags.
The upstream extra double check still fails in the Core.Sub dependency.
Kitcat rises from 54 to 62 of 360 paths, including two modules with no
local definitions whose imports were checked in full.

## Controls

[ABBA measurements](controls.tsv) used fresh reference processes on arm64
macOS with pinned OxCaml. The module trial compares dd7ff0e2 with the
first local-selection patch on 7851d826, before marking local public
opens. Both checked 76 definitions. Underlying rose from 94.7 to 96.1
million mean instructions, while Biinv fell from 430.1 to 428.1 million.
Peak RSS rose by 160 KiB. The absurd pattern change compares d4b6d199
with 9e11e2ff over nine definitions. Peak RSS stayed at 20,987,904 bytes.
These small samples establish matching outputs, with no speed claim.
