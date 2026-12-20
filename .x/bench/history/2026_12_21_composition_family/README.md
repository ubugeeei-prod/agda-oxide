# Inspect inferred families at the input to a composition

## Additional projects

The [previous 5,858](../2026_12_21_zariski_locale/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,859 of 9,424** (62.17%).

TypeTopology reaches 844 of 1,035 files. Agda 2.8.0 accepted
the [original Games.Discussion](sources.sha256) in ordinary mode.
The extra double check remains blocked in Naturals.Order as in
decision 2441. Release builds previously rejected the recursive
call at 211:3. All [four modes](integration.tsv) now check
[280 definitions](checks.txt) with one job and the default budgets.
The [termination change](../../../decisions/2994_composition_family.md) passed the lint audit and 1,376
native cases with the dependent pair fixes.

The pinned release controls alternate 2ab0a1259 (A) with the combined
checker (B), four runs each in reference mode. The 104 definitions
of [Games.FiniteHistoryDependent](controls268.tsv) took 0.908 and
0.880 s mean user CPU. Peak RSS rose from 114,573,312 to 115,048,448
bytes. For the 810 definitions of [Locales.PatchLocale](controls474.tsv)
the means were 3.143 and 3.125 s and peaks were 226,361,344 and
225,607,680 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,817 / 12,343** cumulative
successes (63.33%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_zariski_locale/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2701 | 3071 | 87.95% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 48 | 75 | 64.00% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 339 | 472 | 71.82% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 89 | 94 | 94.68% |
| `mech_type_theories` | 227 | 227 | 100% |
| `miller` | 35 | 35 | 100% |
| `one_lab` | 0 | 763 | 0.00% |
| `plfa` | 26 | 26 | 100% |
| `ps_lenses` | 23 | 23 | 100% |
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 57 | 75 | 76.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 844 | 1,035 | 81.55% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,859** | **9,424** | **62.17%** |
