# Check abstract binding trees with rewrite rules under lambdas

## Additional projects

The [previous 6,507](../2026_12_22_type_topology_binary_systems_index/current.txt)
plus [eight paths](additions.txt) bring the [cumulative count](current.txt)
to **6,515 of 9,424** (69.13%). abstract_binding_trees reaches 35 of 101.

[Decision 3569](../../../decisions/3569_higher_order_rewrite_patterns.md)
describes the change. The release checker at `a6f393800`, SHA-256
`d5577d8200453abb8cfb96e90e9782120ecf93a6374331a7d820b4855bb769e5`,
accepted 909 definitions in total.
All [four modes](integration.tsv) gave identical [results](checks.txt)
with one job, compact diagnostics, the manifest roots, default limits and
`OCAMLRUNPARAM=o=25`. Up to six processes ran together on a shared
machine, so the times show scale only.

Agda 2.8.0 checked the [same sources](sources.sha256) with
`--double-check` and the project's library file.

## Remaining rewriting files

Agda rejects StepIndexedLogic2 (`≤′-refl` is no longer a constructor)
and the files that import it. It also rejects the
`--without-K` files that import a module without that flag, and
CastEval, which has a hole. It accepts CastDeterministic and
SystemFSafe, which ag2o still rejects. StepIndexedLogic, CastSafeLogic
and CastLogRelLogic did not finish within 280 seconds in Agda.

## Regression check

The 77 previously counted files that mention rewriting kept their
verdicts. 54 passed in the first run. The other
23 were rerun with corrected options before and after the change.
Both builds accept 22. Both exhaust the budget on agda-unimath's
`synthetic-homotopy-theory` index, which the cumulative count keeps from
an earlier revision.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,477 / 12,343** cumulative
successes (68.68%). The [previous counts](../2026_12_22_type_topology_binary_systems_index/README.md#pinned-inventory)
are unchanged outside abstract_binding_trees. This count spans multiple
revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 35 | 101 | 34.65% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 3025 | 3071 | 98.50% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 52 | 75 | 69.33% |
| `cs410_14` | 16 | 48 | 33.33% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 93 | 404 | 23.02% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 107 | 203 | 52.71% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 438 | 472 | 92.80% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 33 | 101 | 32.67% |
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
| `standard_library_meta` | 58 | 75 | 77.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 993 | 1,035 | 95.94% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,515** | **9,424** | **69.13%** |
