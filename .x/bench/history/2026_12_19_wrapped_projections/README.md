# Projection goals under transparent arrows

## Additional projects

The [5,076 successes](current.txt) cover 53.86% of 9,424 paths.
All [5,074 previous paths](../2026_12_19_linear_or_affine_nr/current.txt) are retained.

[Agda Prelude](../../../decisions/2622_wrapped_projections.md) reaches
132 of 139. Agda 2.8.0 checked the [unchanged inputs](sources.sha256)
in a separate export with `--no-default-libraries -i src`, reporting a
RewritesNothing warning in Tactic.Nat.Auto.Lemmas. The release checker
used fresh one-job processes, compact diagnostics, the src include root
and default budgets. All [four modes](integration.tsv) agreed on the
[definition counts](checks.txt). All previous 130 Prelude paths
replayed with matching definition counts and warnings after sorting.

The [controls](controls.tsv) compare Numeric.Nat.GCD.Properties at
fd47cdfb7 with the opaque argument changes (A) and at 63d8e24a5 with
the wrapped projection change (B). Both checked 77 definitions.
Two ABBA groups averaged 2.553 and 2.513 user seconds, with peak
RSS of 107,151,360 and 107,085,824 bytes respectively. The builds
also differ by c228eee63. Concurrent jobs were active.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,033 / 12,343** cumulative
successes (56.98%). The [previous counts](../2026_12_19_linear_or_affine_nr/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 38 | 73 | 52.05% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 132 | 139 | 94.96% |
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
| `cubical_mini` | 190 | 546 | 34.80% |
| `equality` | 65 | 203 | 32.02% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 311 | 472 | 65.89% |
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
| **All 47** | **5,076** | **9,424** | **53.86%** |
