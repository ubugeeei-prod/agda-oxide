# Verify the enriched underlying pseudofunctor

## agda-categories

The [previous 489](../2026_12_21_closed_record_dependencies/categories.txt) plus
[this root](additions.txt) bring the [cumulative count](categories.txt)
to **490 of 502** (97.61%).

The release at `6778bec1d` with the change in `2794ab137`
checked [1,810 definitions](checks.txt) with
[all four evaluators](integration.tsv), one job, compact
diagnostics and default checker limits. The runtime used
`OCAMLRUNPARAM=o=15` for garbage collection. The initial
reference run included four passive stack samples. A separate
reference build at `73142ed6f` with `b3777abb2` and `2794ab137`
confirmed the same result.

Agda 2.8.0 checked the same pinned root with warm imports in
80.24 s elapsed, using the agda-categories and standard library
source directories.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,327 / 12,343** cumulative
successes (67.46%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_isometry_functoriality/README.md#pinned-inventory)
change only for `agda_categories`. The [47 additional projects](current.txt)
retain 6,365 of 9,424 paths (67.54%).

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
| `agda_unimath` | 3009 | 3071 | 97.98% |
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
| `cubical_categorical_logic` | 88 | 404 | 21.78% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 93 | 203 | 45.81% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 414 | 472 | 87.71% |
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
| `standard_library_meta` | 58 | 75 | 77.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 925 | 1,035 | 89.37% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,365** | **9,424** | **67.54%** |
