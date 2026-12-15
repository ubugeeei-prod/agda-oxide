# Typed quantities and constructor patterns

[Decision 2120](../../../decisions/2120_typed_quantities.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,596](../2026_12_16_public_selections/README.md)
plus 12 newly verified paths bring the total to **3,608 of 9,424** (38.29%).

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
| `agda_core` | 15 | 25 | 60.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1932 | 3071 | 62.91% |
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
| `cubical_mini` | 13 | 546 | 2.38% |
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
| `kitcat` | 3 | 360 | 0.83% |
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
| `standard_library_meta` | 45 | 75 | 60.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 501 | 1035 | 48.41% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,569** | **9,424** | **37.87%** |

## Verification

All [48 checks](samples.tsv) used the combined implementation of
`5f656109`, one fresh process per source and evaluator, with
`check --jobs 1 --diagnostics compact --eval-mode MODE` and the
manifest include paths. Reference, cached, native and projection
agree on the 336 definitions across the 12 files. The upstream
Agda 2.8.0 checker accepted all of them with the original library flags.

- Cubical Mini reaches 13/546. Prim.Type and Prim.Interval, plus
  Notation.Reflexivity, Notation.Decidability and Notation.Brackets,
  add 44 definitions. Prim.Interval only re-exports names.
- Agda Core reaches 15/25. [Inferred indices and instance search](../2026_12_16_erased_constructor_parameters/README.md)
  unblock five more roots after Strengthening.
  [Constructor notation](../2026_12_16_constructor_pattern_notation/README.md)
  adds Reduce and Rules.Conversion. The seven files add 292 definitions.
