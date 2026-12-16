# Pointwise path domains in Cubical Mini

[Decision 2233](../../../decisions/2233_pointwise_path_domains.md) · [Additions](additions.txt) · [Samples](samples.tsv) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,822](../2026_12_16_logical_quotients/README.md) plus 2 newly verified paths
bring the total to **3,824 of 9,424** (40.58%).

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
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 296 | 472 | 62.71% |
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
| `mech_type_theories` | 60 | 227 | 26.43% |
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
| **All 47** | **3,824** | **9,424** | **40.58%** |

## Verification

With pinned OxCaml 5.4.0+ox, `8d89c4b1c` failed both roots at
`Foundations/Pi/Properties.agda:67:50`. The change checked all 54
definitions and the re-export in fresh processes with `check --jobs 1`,
`--include .x/fixtures/git/cubical_mini/src`, each of the four
`--eval-mode` values, package options and default limits. Both roots
are absent from the [previous list](../2026_12_16_logical_quotients/current.txt).

Agda 2.8.0 accepted both unchanged files at pin `fba95bc96` with
`--no-default-libraries` from the package root. With the additional
`--double-check` option the upstream checker stopped in the existing
dependency `Foundations/Prim/Extension.agda:20` with `RelevanceMismatch`.

Cubical Mini reaches **77 of 546**. HLevel/Closure remains open.

## Focused checks

The [first expression context case](../../../../agda-oxide/semantics/elab/expressions/expression_context_test.ml)
reduces the failure to a lambda whose domain comes from the last
operand. In a standalone module named `Direct`, each mode checked 13
definitions at 1,088 steps and reported resource exhaustion at 1,087.
Upstream Agda with `--no-libraries --double-check` and all four modes
agreed on four successes and seven rejections. The controls cover
a typed binder, equivalent witnesses under eta, ambiguous witnesses
without eta, missing evidence, a non-function action, a hole, incorrect
path endpoints and two wrong operand types.
An additional negative case checks that a record field from the
newly inferred domain competes with a global instance. The upstream
checker and all four modes report both candidates.

The expression, instances, elab, metas and heads suites passed 583
named cases including the differential tests.

## Prior coverage and cost

[Four runs](controls.tsv) measured the 75 previously recorded Cubical
Mini roots in list order, one reference-mode process per run, using
the same flags as above and macOS `/usr/bin/time -lp`. The baseline is
`8d89c4b1c`. The candidate adds this change only. All four outputs
matched byte for byte. Mean wall time rose 1.81%, user time rose 3.74%,
peak RSS rose 0.30% and retired instructions fell 1.15%. Wall times
varied from 6.76 to 8.70 seconds on the shared machine. Two runs per
version do not establish a timing improvement.
