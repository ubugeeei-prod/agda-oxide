# Retry dependent constructor choices after a recursive split

## Additional projects

The [previous 5,887](../2026_12_21_ordinal_sup_sum/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,888 of 9,424** (62.48%).

Graded Type Theory reaches 349 of 472. Agda 2.8.0 checked
[Erasure.Combined.Equivalent](sources.sha256) in ordinary mode in
136.65 s with 4,869,308,416 bytes maximum RSS. The release build
with the opaque copy and recursive choice changes checked
[2,099 definitions](checks.txt) in [all four modes](integration.tsv)
using one job, compact diagnostics, the default limits and the OCaml
runtime setting `o=60`. The combined reference run on c71d868f8
with the recursive choice change agreed. Lint and 1,948 native
cases passed.

On Cubical Mini's Data/Nat/Path.agda [eight runs](controls.tsv)
with identical results (10 definitions) compared builds before and
after the recursive choice change. Median user CPU went from
2.305 to 2.255 s and maximum RSS from 103,907,328 to 104,955,904
bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,846 / 12,343** cumulative
successes (63.57%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_ordinal_sup_sum/README.md#pinned-inventory)
change only for `graded_type_theory`. This count spans multiple revisions.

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
| `agda_unimath` | 2710 | 3071 | 88.24% |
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
| `type_topology` | 854 | 1,035 | 82.51% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,888** | **9,424** | **62.48%** |
