# Retain declared instances in a partially applied module

## Additional projects

The [previous 5,879](../2026_12_21_ordinal_closure/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,880 of 9,424** (62.39%).

TypeTopology reaches 850 of 1,035. Agda 2.8.0 accepted
[Locales.FormalTopology.Category](sources.sha256) in ordinary mode in
23.49 s. The previous release failed at 243:10 with no instance for
Canonical-Map. The combined release including the withheld family
change checked [446 definitions](checks.txt) in [each mode](integration.tsv)
using one job, compact diagnostics and the default limits.

The adjacent specification passed Agda with double checking and
the reference evaluator with 146 definitions. On the two adjacent
formal topology modules, the [ABBA samples](controls.tsv) compare
1aa28b458 with this change alone. Mean user CPU for Morphism went
from 1.44 to 1.45 s and maximum RSS from 133,644,288 to 133,857,280
bytes. For Definition the means were 1.405 and 1.410 s and maximum
RSS was 132,349,952 and 133,414,912 bytes. Both outputs agreed.
The combined native run passed 1,898 cases and the lint audit.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,838 / 12,343** cumulative
successes (63.50%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_ordinal_closure/README.md#pinned-inventory)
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
| `agda_unimath` | 2707 | 3071 | 88.15% |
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
| `graded_type_theory` | 348 | 472 | 73.73% |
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
| `type_topology` | 850 | 1,035 | 82.13% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,880** | **9,424** | **62.39%** |
