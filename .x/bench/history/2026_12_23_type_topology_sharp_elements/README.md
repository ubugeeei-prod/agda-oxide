# Check Locales.LawsonLocale.SharpElementsCoincideWithSpectralPoints in TypeTopology

## Additional projects

The [previous 6,563](../2026_12_23_type_topology_compact_elements/current.txt)
plus [this path](additions.txt) bring the [cumulative count](current.txt)
to **6,564 of 9,424** (69.65%).

The [acceptance audit](../2026_12_22_agda_acceptance/README.md) accepts every addition.
Excluding the same 2,664 upstream rejections leaves **6,564 / 6,760**
(97.10%). In that audit, of the remaining 196, 131 are accepted and 65 undetermined.
TypeTopology reaches **1,012 / 1,035** (97.78%), with 23 accepted files left.

Release build `36de905b3` checked the [additions](additions.txt) with
[identical results](checks.txt) in [four modes](integration.tsv).
Run each [source](sources.sha256) separately with the manifest include
root and default budgets. The recorded runs used `OCAMLRUNPARAM=o=25`.

```sh
dir=.x/fixtures/git
rtk proxy ag2o check --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/type_topology/source" \
  "$file"
```

## Agda replay

Agda 2.8.0 exited successfully for each root. Extract the source tree and project descriptor once and run each root
from that directory with the project flags and no default libraries.
The same directory can reuse interfaces built by earlier checks.

```sh
rtk proxy git -C .x/fixtures/git/type_topology archive db9692d2733ffa5dca6256b6ad35e61cc53ccce3 source typetopology.agda-lib | rtk proxy tar -xf - -C "$work"
rtk proxy sh -c 'cd "$1" && agda --no-default-libraries "$2"' _ "$work" "$root"
```

| Root | Wall s | User s | Maximum RSS in bytes |
| --- | ---: | ---: | ---: |
| `source/Locales/LawsonLocale/SharpElementsCoincideWithSpectralPoints.lagda` | 4.83 | 4.17 | 451444736 |

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,526 / 12,343** cumulative
successes (69.08%). The [previous counts](../2026_12_23_type_topology_compact_elements/README.md#pinned-inventory)
are unchanged outside TypeTopology. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 37 | 101 | 36.63% |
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
| `equality` | 133 | 203 | 65.52% |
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
| `schmitty` | 22 | 48 | 45.83% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 58 | 75 | 77.33% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 1,012 | 1,035 | 97.78% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,564** | **9,424** | **69.65%** |
