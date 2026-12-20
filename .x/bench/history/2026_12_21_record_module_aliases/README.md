# Keep record module aliases under their enclosing binders

## agda-categories

The [previous 485](../2026_12_16_spans_properties/categories.txt) plus
[this module](additions.txt) bring the [cumulative count](categories.txt)
to **486 of 502** (96.81%).

[EnrichedCats](sources.sha256) checks [771 definitions](checks.txt)
in [four modes](integration.tsv) after the [change](../../../decisions/2947_record_module_aliases.md).
Agda 2.8.0 accepted the file in ordinary mode. A separate upstream
double-checking run was stopped by an external memory guard. The baseline
retains the [correction for Ran](../2026_12_17_deferred_calls/README.md#correction).
Ran still exhausted its checking budget in a fresh run at ffa58f865.

The [synthetic control](controls.tsv) repeatedly aliases a module containing
a field projection. Define a parameterized module Origin with a record
Box indexed by an element and one field of the parameter type. Define
3,000 aliases of Origin.Box in a second parameterized module. Instantiate
the latter at Bool. Each test applies the corresponding projection to an
element of `Origin.Box Bool true`. All runs checked 6,000 definitions.
Mean user CPU rose from 0.060 s at 029ed490b to 0.0725 s after the change,
near the timer's resolution. Peak RSS rose from 41,811,968 to 45,826,048
bytes (+9.6%) with the additional forwarding definitions.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,717 / 12,343** cumulative
successes (62.52%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_unimath_aggregates/README.md#pinned-inventory)
change only for agda-categories. The [47 additional projects](current.txt)
stay at 5,759 of 9,424. This count spans multiple revisions.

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
| `agda_unimath` | 2648 | 3071 | 86.23% |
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
| **All 47** | **5,759** | **9,424** | **61.11%** |
