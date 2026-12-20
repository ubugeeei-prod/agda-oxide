# Infer a list from a complete neutral pair call

## Additional projects

The [previous 5,690](../2026_12_20_pruned_pair_fields/current.txt) plus
[these 6 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,696 of 9,424** (60.44%).

Cubical Mini reaches **531 of 546**. The
[comparison](../../../decisions/2908_neutral_pair_calls.md) reaches
the list argument of `unsnoc-map` at Data.List.Operations.Properties:502.
Agda 2.8.0 accepted the [six original inputs](sources.sha256) with
`--no-default-libraries -i src` and the package descriptor.
[Definition counts](checks.txt) agree in [all four modes](integration.tsv)
on top of `4720ca3c2` with one job per checker.

Other imports now reach the type of a disjointness witness in Discrete,
a generalization warning in Rel, a projection in Lex.Bounded, and an
implicit argument in Unsafe.Data.String.Properties.Unsafe. All four
remain in the denominator.

The [controls](controls.tsv) use Order.Constructions.Nat (63 definitions)
in the release reference checker before the concurrent termination
update. A uses the production code of `98a5e7310` and B adds the pair
comparison. Mean user time rose from 9.673 s to 9.750 s in two ABBA
rounds. Maximum peak RSS rose from 431259648 to 433520640 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,653 / 12,343** cumulative
successes (62.00%). 16 projects have a success for every path.
The [previous counts](../2026_12_20_pruned_pair_fields/README.md#pinned-inventory)
change only for `cubical_mini`. This count spans multiple revisions.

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
| `agda_unimath` | 2637 | 3071 | 85.87% |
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
| `graded_type_theory` | 315 | 472 | 66.74% |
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
| **All 47** | **5,696** | **9,424** | **60.44%** |
