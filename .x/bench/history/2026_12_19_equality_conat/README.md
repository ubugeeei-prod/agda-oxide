# Checking conatural numbers in Equality

## Additional projects

[Nested size conversion](../../../decisions/2578_nested_size_infinity.md)
lets Conat.agda check after the fixes to [projection selection](../../../decisions/2575_checked_prefix_projections.md)
and [copattern bounds](../../../decisions/2577_copattern_size_bounds.md).
The [previous 4,952](../2026_12_19_equality_m/current.txt)
plus [this path](additions.txt) give [4,953 of 9,424](current.txt)
(52.56%). Equality reaches 64 of 203.

[Four fresh processes](integration.tsv) reported [821 definitions](checks.txt)
in reference, cached, native and projection modes with both manifest
roots, the release build, one job, compact diagnostics and default limits.
Agda 2.8.0 checked the [same bytes](sources.sha256) in an export of
the pinned revision with `--no-default-libraries --library-file=LIBRARIES -l equality`
and the two pinned library descriptors.

The [reference controls](controls.tsv) checked Codata/Sized/Stream/Instances.agda
using the standard library root. All returned three definitions. Mean user
CPU was 0.1125 s on A (`245cfb6d1`) and 0.1100 s on B (the fix).
Peak resident size was 44,908,544 and 44,761,088 bytes respectively.
One B run took 0.33 s wall time compared to 0.12–0.14 s for the rest.
Other checks ran concurrently.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **6,910 / 12,343** cumulative
successes (55.98%). The [previous counts](../2026_12_19_equality_m/README.md#pinned-inventory)
are unchanged outside Equality. This count spans multiple revisions.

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
| `equality` | 64 | 203 | 31.53% |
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
| **All 47** | **4,953** | **9,424** | **52.56%** |
