# Public selections and dependent checking

[Decision 2115](../../../decisions/2115_usage_warning_reexports.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,569](../2026_12_16_record_receivers/README.md)
plus 27 newly verified paths bring the total to **3,596 of 9,424** (38.16%).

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
| `agda_core` | 8 | 25 | 32.00% |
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
| `cubical_mini` | 8 | 546 | 1.47% |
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
| **All 47** | **3,596** | **9,424** | **38.16%** |

## Combined verification

The executable built from `4a7c9fe7` with the usage-warning change
in `1c22b0e3` checked every addition in a fresh process per file and
mode. [All 108 runs](samples.tsv) exited successfully with the same
per-file definition counts across reference, cached, native and projection.
Use `check --jobs 1 --diagnostics compact --eval-mode MODE` with the
manifest include paths and the original library flags and limits.
Agda 2.8.0 also accepted these files. This measures module acceptance.
No additional proofs or compiled executions are implied.

- [Public selections](../../../decisions/2113_public_import_selection.md)
  and usage warnings allow the first 8 Cubical Mini and 3 Kitcat roots.
  All eleven re-export existing definitions.
- TypeTopology adds [two truncation modules](../2026_12_16_nested_unary_trials/README.md)
  and [twelve EffectfulForcing.Internal files](../2026_12_16_nested_environment/README.md).
  Ag2O still emits an extra exact-split warning for `Degrees` at line 56.
  The outer `EffectfulForcing/index.lagda` exhausted the checking budget
  and is excluded.
- [Nested constructor refinement](../2026_12_16_nested_eta_constructors/README.md)
  checks ten definitions in agda-unimath's diagonals of maps.
- Erased constructor parameters and nested field obligations allow
  Agda Core's `Syntax/Strengthening.agda` with 38 definitions.

## Equivalent control

With the same compiler and defaults, TypeTopology's `UF/FunExt.lagda`
reported 37 definitions throughout an ABBA reference run. The short
timings under concurrent load do not establish a speedup.

| Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | ---: | ---: | ---: | ---: |
| `87763129` | 0.12 | 0.12 | 35291136 | 1089817124 |
| `1c22b0e3` | 0.12 | 0.12 | 35160064 | 1089487990 |
| `1c22b0e3` | 0.12 | 0.12 | 34947072 | 1089514312 |
| `87763129` | 0.14 | 0.13 | 35127296 | 1089756661 |
