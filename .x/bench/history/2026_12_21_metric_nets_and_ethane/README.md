# Check nets, finite sequences and ethane

## Additional projects

The [previous 6,075](../2026_12_21_natural_substitution/current.txt) plus
[these 5 paths](additions.txt) bring the [cumulative count](current.txt)
to **6,080 of 9,424** (64.52%).

Agda Unimath reaches 2,855 of 3,071. The [four evaluators](integration.tsv)
agree on [7, 19, 1, 7 and 50 definitions](checks.txt) with one job,
compact diagnostics and unchanged limits.

At `549d14c99` the pinned release checks inhabited finitely enumerable
subsets of the reals and both net modules. Ordinary Agda 2.8.0 accepted
the first in 18.29 s, and Agda with double checking accepted the metric
space and located metric space nets in 25.43 and 17.03 s respectively.

At `a8ae24771` the finite sums of nonnegative reals pass (ordinary Agda
31.83 s). The [refined pair change](../2026_12_21_refined_pair_abstraction/README.md)
at `0c4d5034d` passes ethane (Agda with double checking 18.40 s).

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,041 / 12,343** cumulative
successes (65.15%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_natural_substitution/README.md#pinned-inventory)
change only for `agda_unimath`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 27 | 101 | 26.73% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2855 | 3071 | 92.97% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 52 | 75 | 69.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 90 | 203 | 44.33% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 354 | 472 | 75.00% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 19 | 101 | 18.81% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 94 | 94 | 100% |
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
| `type_topology` | 879 | 1,035 | 84.93% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,080** | **9,424** | **64.52%** |
