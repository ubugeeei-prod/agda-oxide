# Retain completed calls across local constructor splits

## Additional projects

The [previous 5,952](../2026_12_21_rational_extension_and_similarity/current.txt) plus
[these 5 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,957 of 9,424** (63.21%).

TypeTopology reaches 869 of 1,035. Ordinary Agda 2.8.0 accepted Slice
Algebras, Embedding, IdentityViaSIP, Monad and the index in 3.03, 2.40,
3.56, 2.20 and 2.34 s. The release at f37f5e669 with this change checked
[76, 27, 35, 49 and 0 definitions](checks.txt) in [each mode](integration.tsv)
with one job, compact diagnostics and default limits. Construction is a
previously counted import and adds no coverage.

The reduced nested split now fits in 6,500 steps in every evaluator,
with a reference minimum of 5,507 versus 7,547. At 200 steps it still
reports resource exhaustion. A change of index gives a type error as
in Agda with double checking. A separate proof-parameter variant took
16,262 steps, up from 16,258.

The [controls](controls.tsv) compare 37fb2d9aa (s170base) with this
change (s170p2). The same 332 and 178 definitions checked on both builds.
Mean user time for EquivalenceExamples fell from 0.43 to 0.42 s and
maximum RSS from 68,370,432 to 68,255,744 bytes. The deprecated structure
identity control rose from 0.615 to 0.650 s and maximum RSS fell from
88,948,736 to 88,932,352 bytes. Other jobs ran concurrently.

Lint and 1,653 named cases passed on a combined build including a
pair refinement change. It also checked all 41 definitions of Slice
Construction in reference mode.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,915 / 12,343** cumulative
successes (64.13%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_rational_extension_and_similarity/README.md#pinned-inventory)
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
| `agda_unimath` | 2759 | 3071 | 89.84% |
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
| `type_topology` | 869 | 1,035 | 83.96% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,957** | **9,424** | **63.21%** |
