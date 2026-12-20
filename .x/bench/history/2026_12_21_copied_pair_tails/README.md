# Recover nested tails after copying a parameter

## Additional projects

The [previous 5,827](../2026_12_21_graded_type_theory_conversion_inversion/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,828 of 9,424** (61.84%).

Graded Type Theory reaches 333 of 472. At f0544b4d0 the checker
could not match the pair at line 70 of Graded.Heap.Normalization.
The [new inverse](../../../decisions/2971_copied_pair_tails.md) checks all
[555 definitions](checks.txt). The [original source](sources.sha256)
passed ordinary Agda 2.8.0 with the pinned libraries. The successful
run reused imports from an earlier interrupted attempt.

All [four release modes](integration.tsv) used one input, one job,
compact diagnostics and the manifest include roots with default limits.
The combined checker contains decision 2965 and pending reflection
support for speculative unification. It passed lint and 1,923 named
cases. The context and inverse substitution examples passed the pinned
Agda double check and the release checker.

Alternating reference checks isolate the original pair change at
f0544b4d0. [Substitution](substitution.tsv) checked 154 definitions,
median user time 1.365 to 1.335 s and maximum RSS 201,850,880 to
201,998,336 bytes. [Function-universe](function_universe.tsv) checked
1,495 definitions, 2.945 to 2.865 s and 269,615,104 to 270,860,288
bytes. Both peaks rose slightly.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,786 / 12,343** cumulative
successes (63.08%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_graded_type_theory_conversion_inversion/README.md#pinned-inventory)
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
| `agda_unimath` | 2684 | 3071 | 87.40% |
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
| `graded_type_theory` | 333 | 472 | 70.55% |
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
| `type_topology` | 837 | 1,035 | 80.87% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,828** | **9,424** | **61.84%** |
