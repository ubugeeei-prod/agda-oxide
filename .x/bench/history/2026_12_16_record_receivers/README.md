# Record receivers in Agda Core and level domains in TypeTopology

[Decision 2110](../../../decisions/2110_reexported_record_receivers.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,560](../2026_12_16_bound_instance_levels/README.md)
plus 9 newly verified paths bring the total to **3,569 of 9,424** (37.87%).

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
| `agda_core` | 7 | 25 | 28.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1931 | 3071 | 62.88% |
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
| `cubical_mini` | 0 | 546 | 0.00% |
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
| `kitcat` | 0 | 360 | 0.00% |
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
| `type_topology` | 487 | 1035 | 47.05% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,569** | **9,424** | **37.87%** |

## Agda Core

Agda Core reaches **7/25**. Four roots below already passed at
`12802ee0`. Restoring the record receiver in `28c6538e` enables
Weakening and VarInTerm. The original six modules passed with
Agda 2.8.0 and the four Ag2O modes. Follow the
[private library setup](../2026_12_15_record_parameter_erasure/README.md)
with Agda Core `0c2d2cf3`, Scope `e12c62a9` and agda2hs `abc5e129`.
Use one job, compact diagnostics and default limits per root.
All four modes agreed on every report. Times are elapsed seconds.

| File under src/Agda/Core | Definitions | Reference | Cached | Native | Projection |
| --- | ---: | ---: | ---: | ---: | ---: |
| GlobalScope.agda | 18 | 0.15 | 0.15 | 0.15 | 0.15 |
| Name.agda | 50 | 0.15 | 0.15 | 0.15 | 0.14 |
| Syntax/Context.agda | 12 | 0.15 | 0.15 | 0.15 | 0.16 |
| Syntax/Term.agda | 65 | 0.15 | 0.15 | 0.15 | 0.16 |
| Syntax/Weakening.agda | 43 | 0.16 | 0.16 | 0.16 | 0.16 |
| Syntax/VarInTerm.agda | 26 | 0.16 | 0.16 | 0.16 | 0.16 |

The module suite passed 42 cases and the differential test. Agda
with `--double-check` and all four modes agreed on the five reduced
cases in the decision. Strengthening and Substitute still have
unsolved implicit arguments at 25:63 and 130:41 respectively.

## TypeTopology

The [level domain change](../2026_12_16_shared_level_domains/README.md)
integrated as `8fa55358` checks Dominance.Lifting, Dominance.Initial
and Dominance.index. This brings TypeTopology to **487/1,035**.
Agda 2.8.0 accepted all three original roots with
`--no-default-libraries` at `db9692d2`.

## Equivalent control

Repeat the Agda Core check for Syntax/Term.agda in reference mode
with the pinned development compiler and `/usr/bin/time -lp` on macOS
arm64. A is `8fa55358` and B adds the receiver change.
All eight results matched at 65 definitions. Median user time stayed
at 0.14 s and median elapsed time moved from 0.16 to 0.155 s. Median
instructions changed by less than 0.01% and median peak RSS fell
0.15%. The first A run took 0.82 s. No speedup is inferred.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.82 | 0.14 | 33439744 | 1220533054 |
| B | 0.15 | 0.14 | 33439744 | 1202694664 |
| B | 0.15 | 0.14 | 33341440 | 1202548580 |
| A | 0.15 | 0.14 | 33390592 | 1202947706 |
| B | 0.16 | 0.14 | 33325056 | 1216507998 |
| A | 0.16 | 0.14 | 33357824 | 1202278495 |
| A | 0.16 | 0.14 | 33456128 | 1201982460 |
| B | 0.16 | 0.14 | 33390592 | 1202626851 |
