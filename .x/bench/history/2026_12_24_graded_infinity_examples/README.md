# Check the natural numbers with infinity examples

## Additional projects

The [previous 6,580](../2026_12_24_categories_kleisli_restriction/current.txt) plus
[this root](additions.txt) bring the [cumulative count](current.txt) to
**6,581 of 9,424** (69.83%). Graded Type Theory reaches **439 / 472**
(93.01%), with 33 paths outstanding.

The [acceptance audit](../2026_12_22_agda_acceptance/README.md) timed
out on this root. [Agda 2.8.0 accepted it](../../../decisions/3735_graded_type_theory_timeouts.md)
in 191.87 seconds on replay. Excluding the same 2,664 upstream
rejections leaves **6,581 / 6,760** (97.35%). Of the remaining 179,
the audit accepted 116 and left 63 undetermined. With the
[additional replays](../../../decisions/3757_graded_timeout_results.md)
and the literature checks, 150 are accepted and 29 undetermined.

The release build of `b088e6901` checked the [pinned source](sources.sha256)
in [four modes](integration.tsv) with [identical output](checks.txt).
Use one fresh process per mode with the default checking budgets. Other
checks ran concurrently. The reference process stayed below its external
8,900,000 KiB resident memory guard.

```sh
dir=.x/fixtures/git
rtk proxy env OCAMLRUNPARAM=b,o=12 /usr/bin/time -lp ag2o check \
  --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/graded_type_theory" --include "$dir/standard_library/src" \
  "$dir/graded_type_theory/Graded/Modality/Instances/Nat-plus-infinity/Examples.agda"
```

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,554 / 12,343** cumulative
successes (69.30%). Only Graded Type Theory changed from the
[previous counts](../2026_12_24_categories_kleisli_restriction/README.md#pinned-inventory). Counts
span multiple revisions.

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
| `graded_type_theory` | 439 | 472 | 93.01% |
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
| **All 47** | **6,581** | **9,424** | **69.83%** |
