# agda-unimath under per-module budgets, fourth batch

[Cumulative list](current.txt) · [Additions](additions.txt)

## Additional projects

The [previous 4,488](../2026_12_16_per_module_unimath_3/current.txt) plus
65 paths bring the total to **4,553 of 9,424** (48.31%): 63 in
agda-unimath, now **2,405 of 3,071**, and two in TypeTopology, now
**754 of 1,035**. The sweep had finished 1,206 of the 1,412 unchecked
paths. The forward Testboxes built `1e8585a07`. The three that walk the
lists from the end built the `main` they were started from, which
includes the same per-module budget.

The forward run accepted `foundation/set-quotients.lagda.md` on Linux
x86-64. A release build of `1e8585a07` on macOS arm64 and a later Linux
build both exhaust its budget, so its acceptance and that of its
dependents is recorded for that run only. The difference is open.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 17 | 101 | 16.83% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 2405 | 3071 | 78.31% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 31 | 75 | 41.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 298 | 472 | 63.14% |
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
| `mech_type_theories` | 61 | 227 | 26.87% |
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
| `type_topology` | 754 | 1035 | 72.85% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **4,553** | **9,424** | **48.31%** |
