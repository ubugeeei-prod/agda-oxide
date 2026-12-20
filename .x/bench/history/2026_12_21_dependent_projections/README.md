# Defer checked first projections in dependent indices

## Additional projects

The [previous 5,945](../2026_12_21_sigma_substitution/current.txt) plus
[these 3 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,948 of 9,424** (63.12%).

TypeTopology reaches 864 of 1,035. Ordinary Agda 2.8.0 accepted the three
[original files](sources.sha256) in 0.68, 1.47 and 0.84 s. Before the
change all three InfinitePigeon modules exhausted the reference budget.
The release at 37fb2d9aa with this change checks [10, 2 and 0 local
definitions](checks.txt) in [each mode](integration.tsv) using one job,
compact diagnostics and the default limits. The index checks both imports.

The [controls](controls.tsv) compare 83717e125 (q51base) with this
change (q51p8). The reference evaluator checked four definitions in
ProgramsWithoutSpecificationBis and 280 in Games.Discussion. Mean wall
time was 0.025 s on both builds for the short case. Mean user CPU for
Discussion fell from 3.130 to 3.085 s, and maximum RSS fell from
190,054,400 to 189,251,584 bytes. Concurrent builds limit precision.

The colocated Agda example passed double checking. Lint and 1,504
named native cases passed, covering
cancellation and retry, indirect recursion, wrong equalities, and calls
whose arguments do not match the checked body. Reference checks of Hessenberg, the weaken
variant of AbstractBindingTree, Group and Integer still passed.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,906 / 12,343** cumulative
successes (64.05%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_sigma_substitution/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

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
| `agda_unimath` | 2755 | 3071 | 89.71% |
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
| `equality` | 85 | 203 | 41.87% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 351 | 472 | 74.36% |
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
| `type_topology` | 864 | 1,035 | 83.48% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,948** | **9,424** | **63.12%** |
