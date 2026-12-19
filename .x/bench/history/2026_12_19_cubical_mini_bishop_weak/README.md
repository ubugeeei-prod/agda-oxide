# Cubical Mini weak Bishop finiteness

## Additional projects

The [5,363 successes](current.txt) cover 56.91% of 9,424 paths.
All [5,362 previous paths](../2026_12_19_cubical_mini_finite_instances/current.txt) are retained.

[Ranking the specialised method](../../../decisions/2739_specialised_pair_method.md)
checks all 81 definitions in [Bishop.Weak](additions.txt), including
the proof of unique cardinality.

The [ABBA ABBA control](controls.tsv) checks Bishop.Manifest in
fresh release processes with the reference settings below.
Both builds report 114 definitions. Mean user time increased
from 4.825 s at 9a022bcfc (A) to 4.960 s with this change (B).
Peak RSS was 201,818,112 and 201,244,672 bytes respectively.
Other package replays ran concurrently.

Agda 2.8.0 accepted the [same bytes](sources.sha256) with
`--no-default-libraries -i src` in the pinned export using the
[upstream preparation](../2026_12_19_cubical_mini_binary_tree/README.md).
[Fresh release processes](integration.tsv) agreed on all
[definition counts](checks.txt) in reference, cached, native and
projection modes with one job, compact diagnostics, the src root
and default limits. Cubical Mini reaches 360 of 546.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,320 / 12,343** cumulative
successes (59.30%). The [previous counts](../2026_12_19_cubical_mini_finite_instances/README.md#pinned-inventory)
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
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2495 | 3071 | 81.24% |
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
| `cubical_mini` | 360 | 546 | 65.93% |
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
| `type_topology` | 800 | 1,035 | 77.29% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,363** | **9,424** | **56.91%** |
