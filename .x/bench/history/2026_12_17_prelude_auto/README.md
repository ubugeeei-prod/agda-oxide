# Checking the agda-prelude arithmetic tactic

## Additional projects

The [previous 4,611](../2026_12_17_nested_x86/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt) to
**4,612 of 9,424** (48.94%).

The [do continuation change](../../../decisions/2407_do_instances.md)
at 257bf3d4f lets the checker resolve the format string at
`Tactic/Nat/Auto.agda:45`. The [seven definitions](checks.txt)
gave identical compact output with one job and the manifest include
directory in reference, cached, native and projection modes.

The corpus collector checked 139 paths, retaining all 98 previous
successes with one addition. The other 40 failed without timeouts
or incomplete runs. Of those, 34 reach the use of `auto` in
`Tactic/Nat/Simpl/Lemmas.agda:41` where a catchTC branch leaves
unresolved constraints.

Agda 2.8.0 accepted the new path with `--double-check --no-libraries`
on an export of tracked Agda sources with src as the include directory.
It warned about an ineffective rewrite in Tactic.Nat.Auto.Lemmas.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 17 | 101 | 16.83% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 99 | 139 | 71.22% |
| `agda_unimath` | 2405 | 3071 | 78.31% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 31 | 75 | 41.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 304 | 472 | 64.41% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 3 | 9 | 33.33% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 89 | 94 | 94.68% |
| `mech_type_theories` | 61 | 227 | 26.87% |
| `miller` | 16 | 35 | 45.71% |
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
| `type_topology` | 754 | 1035 | 72.85% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **4,612** | **9,424** | **48.94%** |
