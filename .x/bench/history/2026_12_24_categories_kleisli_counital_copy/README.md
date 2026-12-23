# Check counital copying in the Kleisli category

## agda-categories

The [previous 499](../2026_12_24_categories_symmetric_monoidal_functors/categories.txt) and
[this root](additions.txt) bring the [cumulative count](categories.txt) to
**500 of 502** (99.60%).

Use the release build of `de886bdd8`. The [implementation measurements](../2026_12_24_shared_structure_methods/README.md)
compare the earlier resource failure with the check of the shared
structure and parameter before opening the methods.

All [four modes](integration.tsv) returned the [same result](checks.txt)
for the [pinned source](sources.sha256). Check the root in a fresh process
for each mode, using the default budgets. Other checks ran concurrently.

```sh
dir=.x/fixtures/git
rtk proxy env OCAMLRUNPARAM=b,o=25 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/agda_categories/src" --include "$dir/standard_library/src" \
  "$dir/agda_categories/src/Categories/Category/Monoidal/Construction/Kleisli/CounitalCopy.agda"
```

[Agda 2.8.0-3d04bac](../../../decisions/3801_categories_upstream_checks.md)
accepted this root in 216.29 seconds elapsed.
The replay used `--no-libraries` with the two pinned source directories
and reused upstream interfaces from earlier checks.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,552 / 12,343** cumulative
successes (69.29%). The [previous counts](../2026_12_24_categories_symmetric_monoidal_functors/README.md#pinned-inventory)
change only for agda-categories. The [47 additional projects](current.txt)
retain 6,580 of 9,424 paths. Counts span multiple revisions.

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
| `type_topology` | 1,014 | 1,035 | 97.97% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,580** | **9,424** | **69.82%** |
