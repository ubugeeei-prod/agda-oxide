# Compare projected calls of rigid selectors

## Additional projects

The [previous 5,744](../2026_12_21_congruence_evidence/current.txt) plus
[these 12 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,756 of 9,424** (61.08%).

TypeTopology reaches **822 of 1,035**. Ordinary Agda 2.8.0 accepted
[all twelve sources](sources.sha256) in [separate checks](agda.tsv).
As in decision 2441, upstream's extra `--double-check` fails in the
imported Naturals.Order at 59:37. The reduced positive and negative
cases use double checking.

All twelve paths depend on PCF.Combinatory.PCFCombinators, where the
earlier checker left an implicit argument open at 273:13. The [change](../../../decisions/2945_projected_selectors.md)
gives [matching counts](checks.txt) across [48 checks](integration.tsv).
The three index modules check imports and have no local definitions.

The [PCF.Combinatory.PCF control](controls.tsv) checked 80 definitions
in every run. Mean user CPU moved from 0.185 s to 0.1825 s. Peak RSS
increased from 44,433,408 to 44,646,400 bytes. The baseline includes
the congruence change, and the candidate adds the selector comparison.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,713 / 12,343** cumulative
successes (62.49%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_congruence_evidence/README.md#pinned-inventory)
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
| `agda_unimath` | 2645 | 3071 | 86.13% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 47 | 75 | 62.67% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 543 | 546 | 99.45% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 319 | 472 | 67.58% |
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
| `standard_library_meta` | 56 | 75 | 74.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 822 | 1,035 | 79.42% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,756** | **9,424** | **61.08%** |
