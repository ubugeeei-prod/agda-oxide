# Follow rigid splits in Calf continuations

## Additional projects

The [previous 5,679](../2026_12_20_cubical_mini_pair_sections/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,681 of 9,424** (60.28%).

[Inspecting the discriminant](../../../decisions/2899_nested_rigid_splits.md)
brings agda_calf from 48 to 50 of 73 files. All 48 previous paths
checked again in reference mode. The [two new roots](checks.txt)
matched across [all four evaluators](integration.tsv) in individual
release checks with one job and default budgets. HigherOrderFunction
checks 134 definitions. Decalf imports it and has no definitions of
its own. Both failed at the same bind in the previous build. The
combined build including 83932f72b repeated both successes in all
four modes. Its 23 instance HIR snapshots also matched unchanged.

Agda 2.8.0 accepted the [same sources](sources.sha256) with
`--no-libraries --double-check --prop --guardedness` and both pinned
source roots. Standard library indexed match warnings were retained.

[Controls](controls.tsv) on Examples.Decalf.ProbabilisticChoice
checked 148 definitions in reference mode on 12a7d0f0a (A) and with
the rewrite change (B). Under concurrent checks, mean user time rose
from 4.51 to 4.79 seconds and maximum RSS from 315,113,472 to
315,736,064 bytes. A [repeat](repeat.tsv) after the package replay
averaged 3.930 and 3.933 seconds, with peaks of 314,802,176 and
315,359,232 bytes. These runs establish no speedup.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,638 / 12,343** cumulative
successes (61.88%). 16 projects have a success for every path.
The [previous counts](../2026_12_20_cubical_mini_pair_sections/README.md#pinned-inventory)
change only for `agda_calf`. This count spans multiple revisions.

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
| `agda_unimath` | 2636 | 3071 | 85.84% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 40 | 75 | 53.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 518 | 546 | 94.87% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 314 | 472 | 66.53% |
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
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 50 | 75 | 66.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 800 | 1,035 | 77.29% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,681** | **9,424** | **60.28%** |
