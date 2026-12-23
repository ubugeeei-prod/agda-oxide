# Check Various.Types2019 in TypeTopology

## Additional projects

The [previous 6,578](../2026_12_23_unimath_finite_group_theory/current.txt)
plus [this path](additions.txt) bring the [cumulative count](current.txt)
to **6,579 of 9,424** (69.81%).

The [acceptance audit](../2026_12_22_agda_acceptance/README.md) accepts every addition.
Excluding the same 2,664 upstream rejections leaves **6,579 / 6,760**
(97.32%). The original audit lists 117 of the remaining 181 as accepted
and 64 as undetermined.
TypeTopology reaches **1,013 / 1,035** (97.87%), with 22 files left.

After the [Graded Type Theory replays](../../../decisions/3757_graded_timeout_results.md)
and the literature checks, 152 of the outstanding files are accepted
by Agda and 29 are undetermined.

The release build used `78fd422b9` with the four implementation and test files
from `06d9737ad` listed below. Restore only these paths before building.

- `agda-oxide/semantics/core/rename/rename.ml`
- `agda-oxide/semantics/core/unify/unify_rigid_support.ml`
- `agda-oxide/semantics/core/unify/unify_rigid_support_test.ml`
- `agda-oxide/semantics/core/unify/unify_metavariables.ml`

It checked the [additions](additions.txt) with
[identical results](checks.txt) in [four modes](integration.tsv).
Run each [source](sources.sha256) separately with the manifest include
root and default budgets. The recorded runs used `OCAMLRUNPARAM=b,o=25`.

```sh
dir=.x/fixtures/git
rtk proxy ag2o check --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/type_topology/source" \
  "$file"
```

Agda 2.8.0-3d04bac accepted `agda --no-default-libraries
source/Various/Types2019.lagda` from a copy of the pinned project with
warm interfaces (17.03 seconds elapsed). The source tree and library file
matched the fixture at `db9692d2733ffa5dca6256b6ad35e61cc53ccce3`.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,541 / 12,343** cumulative
successes (69.20%). The [previous counts](../2026_12_23_unimath_finite_group_theory/README.md#pinned-inventory)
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
| `agda_unimath` | 3,039 | 3,071 | 98.96% |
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
| `type_topology` | 1,013 | 1,035 | 97.87% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,579** | **9,424** | **69.81%** |
