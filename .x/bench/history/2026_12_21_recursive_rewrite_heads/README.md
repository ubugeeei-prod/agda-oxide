# Retain indices in directly recursive rewrite heads

## Additional projects

The [previous 5,907](../2026_12_21_modulated_limits/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,908 of 9,424** (62.69%).

Abstract Binding Trees reaches 27 of 101. Agda 2.8.0 accepted
[the original module](sources.sha256) with double checking in
73.80 s. The release at 7cacf112c with this change checked
[29 definitions](checks.txt) in [all four modes](integration.tsv)
using one job, compact diagnostics and the default limits.
Lint and 2,003 named native cases passed.

In the [ABBA comparison](controls.tsv), both builds checked
23 definitions in Calf/CBPV. Mean user CPU was 0.1425 s before
and 0.1400 s after, with maximum RSS of 48,971,776 and 48,955,392
bytes respectively. The difference is near timer resolution.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,866 / 12,343** cumulative
successes (63.73%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_modulated_limits/README.md#pinned-inventory)
change only for `abstract_binding_trees`. This count spans multiple revisions.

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
| `agda_unimath` | 2723 | 3071 | 88.67% |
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
| `graded_type_theory` | 349 | 472 | 73.94% |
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
| `type_topology` | 860 | 1,035 | 83.09% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,908** | **9,424** | **62.69%** |
