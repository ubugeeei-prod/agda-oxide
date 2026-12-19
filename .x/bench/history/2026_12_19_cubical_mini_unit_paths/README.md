# Paths in the unit type in Cubical Mini

## Additional projects

The [5,263 successes](current.txt) cover 55.85% of 9,424 paths.
All [5,262 previous paths](../2026_12_19_unimath_local_rings/current.txt) are retained.

Cubical Mini reaches **309 of 546**. The [retry and section changes](../../../decisions/2682_projected_unit_paths.md)
check `Data.Unit.Path`. The release build also checked `Data.Acc.Base`
(22 definitions) and `Data.Fin.Inductive.Closure` (40) independently
in all four modes. Only the unit path module is new.

The [earlier replay](replay.tsv) used the sources at `987f0b4c5`
for all 306 paths known then, in batches of up to 32 inputs with
one worker. All four modes matched. A subsequent change in `b09af34c3`
regressed `Data.Acc.Base`. This revision restores it.

The [control](controls.tsv) checked all ten definitions in `Data.Nat.Path`
in fresh reference processes twice in ABBA order. A used `b09af34c3`
and B includes both fixes. Mean user CPU time was 1.840 s and 1.835 s
with peak RSS 133,185,536 and 131,629,056 bytes respectively.
The timing ranges overlap.

The [fresh release processes](integration.tsv) used the manifest root,
compact diagnostics, one job and default budgets. Each of the four
modes produced the same [checked output](checks.txt). Agda 2.8.0
accepted the [same inputs](sources.sha256) with `--no-default-libraries`
and the pinned descriptor in a separate export. Both exports used
the [upstream preparation step](../2026_12_19_cubical_mini_discreteness/README.md)
for data instances. All 546 tracked sources matched the pin. The 26
[generated imports](generated.sha256) matched the earlier hashes and
contribute no paths.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,220 / 12,343** cumulative
successes (58.49%). The [previous counts](../2026_12_19_unimath_local_rings/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 48 | 73 | 65.75% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 132 | 139 | 94.96% |
| `agda_unimath` | 2454 | 3071 | 79.91% |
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
| `cubical_mini` | 309 | 546 | 56.59% |
| `equality` | 68 | 203 | 33.50% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 312 | 472 | 66.10% |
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
| `type_topology` | 799 | 1035 | 77.20% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,263** | **9,424** | **55.85%** |
