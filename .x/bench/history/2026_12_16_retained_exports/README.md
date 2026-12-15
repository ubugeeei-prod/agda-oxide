# Retained exports and instance constructors

[Decision 2135](../../../decisions/2135_retained_exports.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,649](../2026_12_16_module_instances/README.md)
plus 12 newly verified paths bring the total to **3,661 of 9,424** (38.85%).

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
| `agda_unimath` | 1935 | 3071 | 63.01% |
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
| `cubical_mini` | 18 | 546 | 3.30% |
| `equality` | 5 | 203 | 2.46% |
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
| `kitcat` | 35 | 360 | 9.72% |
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
| **All 47** | **3,661** | **9,424** | **38.85%** |

## Verification

[48 fresh checks](samples.tsv) cover 12 original paths and 272 definitions
per mode. For each root, use the manifest includes, library options and
default limits with `check --jobs 1 --diagnostics compact --eval-mode MODE`.
Reference, cached, native and projection agree on every definition count.

* 560e12b1 checked two [Agda Core modules](../2026_12_16_solved_receiver_projections/README.md).
  Four remaining test roots depend on termination assumptions for infinite
  fuel. All 25 remain in the denominator.
* a6f91121 checked nine Kitcat paths, including
  [Effect](../2026_12_16_named_inline_records/README.md), and
  [Cubical Mini Extension](../2026_12_16_partial_union/README.md).
  Agda 2.8.0 accepted all originals. Its additional double check of
  Extension reports a relevance mismatch at 20:27.

## Controls

Eight renaming controls agree with Agda in all four modes. Five valid
cases include swapping names, hiding the target and an alias. Three fail
on a retained name, a companion module and a clash in a second directive.
Both clause ellipsis spellings pass and a separate dot remains checked.

Six datatype constructor controls agree. Four eligible cases pass and
two explicit arguments trigger the expected warning. The check, warnings,
instances, imports and pragma suites passed. A separate record instance
constructor still encounters a conservative refusal under fatal warnings.

The later 5adc7242 build also agrees with Agda on five variable signatures.
One and two arguments returning an explicit universe, and a level hole
in a universe, pass. A bare result hole and an ill-typed level fail.

## Equal-output rename control

Reference ABBA with one import of Agda.Builtin.Bool followed by 100
module aliases each renaming true and false to yes and no. The builds
before and after 54cc5d25 both checked zero local definitions. Each
process took 0.01 seconds wall and 0.00 seconds user at timer resolution.

| Build | Peak bytes | Retired instructions |
| --- | ---: | ---: |
| A | 12156928 | 114921549 |
| B | 12156928 | 114664728 |
| B | 12156928 | 114573551 |
| A | 12189696 | 114619459 |

The samples are too close to establish a speedup.
