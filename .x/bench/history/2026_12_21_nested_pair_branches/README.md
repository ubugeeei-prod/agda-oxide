# Split complete nested pairs before checking dependent branches

## Additional projects

The [previous 5,703](../2026_12_21_inferred_trial_types/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,704 of 9,424** (60.53%).

Agda Unimath reaches **2,640 of 3,071**. The
[branch check](../../../decisions/2914_nested_pair_branches.md) handles
the underlying trees of elements of coalgebras for polynomial endofunctors.
Agda 2.8.0 with `--double-check` accepts the [same source](sources.sha256).
All [four release modes](integration.tsv) agree on
[109 definitions](checks.txt) with one job. The combined checker retains
the 76 definitions of `Tactic/Try.agda` in every mode.

The [control](controls.tsv) checks all 30 definitions in
`foundation-core/contractible-types.lagda.md` in reference mode.
A is 1a4173a30 with the reflection change in 5502fed7b.
B adds this copattern change. Mean user time rose from 0.150 to 0.155 s.
Maximum RSS was 49,299,456 bytes in both builds. The integration runs
also include the independent dependent-pair refinement in b1f1be9e8.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,661 / 12,343** cumulative
successes (62.07%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_inferred_trial_types/README.md#pinned-inventory)
change only for `agda_unimath`. This count spans multiple revisions.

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
| `agda_unimath` | 2640 | 3071 | 85.97% |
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
| `cubical_mini` | 531 | 546 | 97.25% |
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
| `schmitty` | 19 | 48 | 39.58% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 51 | 75 | 68.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 800 | 1,035 | 77.29% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,704** | **9,424** | **60.53%** |
