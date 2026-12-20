# Complete the pinned Logrel-MLTT inventory

## Additional projects

The [previous 6,007](../2026_12_21_inherited_coalgebra_indices/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **6,009 of 9,424** (63.76%).

Logrel-MLTT reaches **94 of 94** cumulative successes. The previous
92 paths and the two additions match the entire pinned source set.
Ordinary Agda 2.8.0 checked Canonicity and the Logrel-MLTT entry point
in 11.56 and 10.93 s. The latter imports the project without introducing
its own definitions. With this change on `d3e2ab3ac`, the release checked
[36 and 0 definitions](checks.txt) in [all four modes](integration.tsv)
with one job, compact diagnostics and default limits. Reference peak RSS
was 1,012,121,600 and 1,727,823,872 bytes respectively. The earlier
Canonicity run was stopped above 8 GB during scrutinee quotation.

The [matched ABBA runs](split.tsv) use `e149fdcf9` with the termination
change of decision 3096 as A. B adds only this abstraction change.
Both produced 153 definitions on ShapeView. Mean user CPU changed
from 1.375 to 1.35 s. Peak RSS increased from 202,145,792 to
202,260,480 bytes. On the blocked tree the acceptance and rejection
cases fell from about 226 and 228 million instructions to 123 and
122 million. Agda with double checking confirmed both outcomes and
the dependent pair of tests. The new checks also require the exact
type mismatch and a successful check within 2,000 steps.

The [combined controls](controls.tsv) compare `7ad0bb3ee` with the
coalgebra change of decision 3097 against the integrated release here.
All eight Tools/Nat runs returned seven definitions. Mean user CPU
changed from 0.80 to 0.79 s. The lint audit, 2,014 native cases and
five editor checkpoint cases passed.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,968 / 12,343** cumulative
successes (64.55%). 18 projects have a success for every path.
The [previous counts](../2026_12_21_inherited_coalgebra_indices/README.md#pinned-inventory)
change only for `logrel_mltt`. This count spans multiple revisions.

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
| `agda_unimath` | 2796 | 3071 | 91.05% |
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
| `equality` | 90 | 203 | 44.33% |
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
| `type_topology` | 874 | 1,035 | 84.44% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,009** | **9,424** | **63.76%** |
