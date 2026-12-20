# Infer a hidden pair in a projected family

## Additional projects

The [previous 5,868](../2026_12_21_series_sequences/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,869 of 9,424** (62.28%).

TypeTopology reaches 845 of 1,035 files. The [original module](sources.sha256)
Games.FiniteHistoryDependentRelativeMonadic failed to infer a hidden
argument at 446:21. Agda 2.8.0 accepted it in ordinary mode. With
the [scope change](../../../decisions/3004_projected_pair_scope.md) the combined release checks
[172 definitions](checks.txt) in [four modes](integration.tsv) using
one job and the default limits. The adjacent specification passed
the separate upstream double check. Lint and 1,733 native cases passed.

The [isolated controls](controls.tsv) compare the release through
a313a8bb5 (g42mbase) and the projected family change (g42u1) in
reference mode, two samples each. Games.FiniteHistoryDependent
checked 104 definitions in 1.055 and 0.960 s mean user CPU with
mean peak RSS of 114,081,792 and 114,098,176 bytes. For the 810
definitions in Locales.PatchLocale the means rose from 3.565 to
3.620 s and 225,288,192 to 226,541,568 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,827 / 12,343** cumulative
successes (63.41%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_series_sequences/README.md#pinned-inventory)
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
| `agda_unimath` | 2705 | 3071 | 88.08% |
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
| `graded_type_theory` | 344 | 472 | 72.88% |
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
| `type_topology` | 845 | 1,035 | 81.64% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,869** | **9,424** | **62.28%** |
