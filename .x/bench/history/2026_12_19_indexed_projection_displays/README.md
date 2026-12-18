# Indexed projection displays in Cubical Mini

## Additional projects

[Checking indexed projection displays](../../../decisions/2607_indexed_projection_displays.md)
adds [5 paths](additions.txt) to the [previous 5,021](../2026_12_19_quantified_field_sorts/current.txt).
The [5,026 successes](current.txt) cover 53.33% of 9,424 paths.
Cubical Mini reaches 149 of 546.

Agda 2.8.0 accepted the [same bytes](sources.sha256) in an export
of the pinned revision with `--no-default-libraries -i src` and
the package options. [Fresh release processes](integration.tsv)
used reference, cached, native and projection modes with one job,
compact diagnostics, the src root and default limits. Each mode
reported [22 definitions across five paths](checks.txt).

Release A (bda975155) and B (this change) agreed on all 144 prior
Cubical Mini paths. The [alternating controls](controls.tsv) used
Foundations/Equiv/Fibrewise.agda with the same reference settings
and checked 34 definitions each. Mean user CPU times were 0.7575
and 0.775 seconds at 0.01 second resolution. Peak resident sizes were
71,729,152 and 71,761,920 bytes. B was slower on this run with
other package checks running concurrently.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **6,983 / 12,343** cumulative
successes (56.57%). The [previous counts](../2026_12_19_quantified_field_sorts/README.md#pinned-inventory)
are unchanged outside Cubical Mini. This count spans multiple revisions.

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
| `cubical_mini` | 149 | 546 | 27.29% |
| `equality` | 65 | 203 | 32.02% |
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
| **All 47** | **5,026** | **9,424** | **53.33%** |
