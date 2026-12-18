# Inferring hidden arguments through applied modules

## Additional projects

The [previous 4,921](../2026_12_19_pushout_descent/current.txt) and [two additions](additions.txt)
bring the [ledger](current.txt) to **4,923 of 9,424** paths (52.24%).
TypeTopology reaches 799 of 1,035. Both files stopped at an unsolved
implicit argument to `∥∥Ω-rec` before the [module application change](../../../decisions/2560_applied_families.md).

Agda 2.8.0 accepted both [sources](sources.sha256) in a separate export
of `db9692d2733ffa5dca6256b6ad35e61cc53ccce3` using
`--no-default-libraries -i source` and the original library options.
The release build checked each file under default limits with
`ag2o check --jobs 1 --include .x/fixtures/git/type_topology/source
--eval-mode MODE --diagnostics compact FILE`. The [eight fresh processes](integration.tsv)
gave identical [output](checks.txt) across all four modes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **6,880 / 12,343** cumulative
successes (55.74%). The [previous counts](../2026_12_19_pushout_descent/README.md#pinned-inventory)
are unchanged outside TypeTopology. This count spans multiple revisions.

## Comparison

The [paired runs](controls.tsv) use the same command in reference mode
with `/usr/bin/time -lp`, OxCaml 5.4.0+ox and the release profile.
Base is `03ade9483`. The candidate adds the applied module change to
`1d85bd0f6`, whose intervening commits only change documentation and
coverage records. Each group ran in base, candidate, candidate, base order.
Other checks ran concurrently. The results matched in every pair.

| File | Definitions | Mean user seconds, base → candidate | Mean peak RSS change | Mean instructions change |
| --- | ---: | ---: | ---: | ---: |
| FrameSIP | 368 | 1.265 → 1.240 | +0.15% | −2.62% |
| Homeomorphism-Properties | 297 | 1.315 → 1.285 | −0.61% | −2.39% |

Two samples per build are insufficient to establish a speed change.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 38 | 73 | 52.05% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 127 | 139 | 91.37% |
| `agda_unimath` | 2409 | 3071 | 78.44% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 39 | 75 | 52.00% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 307 | 472 | 65.04% |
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
| `mech_type_theories` | 219 | 227 | 96.48% |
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
| `type_topology` | 799 | 1035 | 77.20% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **4,923** | **9,424** | **52.24%** |
