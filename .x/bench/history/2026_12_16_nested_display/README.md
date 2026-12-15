# Kitcat modules, local levels and Cubical Mini notation

[Decision 2142](../../../decisions/2142_nested_display.md) · [Additions](additions.txt) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,661](../2026_12_16_retained_exports/README.md)
plus 33 newly verified paths bring the total to **3,694 of 9,424** (39.20%).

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
| `cubical_mini` | 26 | 546 | 4.76% |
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
| `kitcat` | 52 | 360 | 14.44% |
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
| **All 47** | **3,694** | **9,424** | **39.20%** |

## Verification

[132 fresh invocations](samples.tsv) cover 33 original roots and 499
definitions per evaluator. Use the manifest include paths, library options
and default resource limits with `check --jobs 1 --diagnostics compact
--eval-mode MODE`. Reference, cached, native and projection agree on each
count. Agda 2.8.0 accepted each unmodified file in ordinary checking mode.

* Kitcat gained 17 paths. The build at 692071b0 checked
  [Base](../2026_12_16_kitcat_base/README.md) and eleven dependents,
  8f340336 checked Sub and the build for e70e455d checked four
  [types with lines](../2026_12_16_erased_cubical_lines/README.md).
  Agda's additional double check reports a relevance mismatch for Sub.
* The build at e4e18bcb checked eight [agda-unimath modules](../2026_12_16_local_carrier_levels/README.md).
  The separate 1-acyclic-types probe stopped at a memory guard and is excluded.
* Cubical Mini gained [Kan](../2026_12_16_local_composition/README.md)
  with the build for e70e455d. Seven notation modules passed on the build for
  fc849c12. These additions are separate from upstream Cubical.

## Focused controls

Agda and all four modes agree on acceptance for two inferred intervals
and three rejected face tests, four accepted and four rejected
instance headers, six named import cases and four repeated
public modifier cases. The header group includes a split declaration.
An invalid parenthesized alias fails at parsing here. Agda rejects it as
a fatal warning. The rejection stage still differs.

Reference ABBA checked a postulate A and 90 records each with a typed
instance parameter and one field of type A. Before and after fc849c12
all runs checked 271 definitions at default warnings. Wall time was
0.01 seconds and user time 0.00 seconds at timer resolution.

| Build | Peak bytes | Retired instructions |
| --- | ---: | ---: |
| A | 13172736 | 124393405 |
| B | 13058048 | 124169578 |
| B | 13058048 | 123922028 |
| A | 13172736 | 124149690 |

This checks for a large regression and does not establish a speedup.
