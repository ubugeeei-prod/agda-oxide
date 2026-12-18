# Checking NonCumulative completeness

## Additional projects

The [previous 4,872](../2026_12_18_mltt_soundness/current.txt)
plus [these 4 paths](additions.txt) bring the [cumulative count](current.txt)
to **4,876 of 9,424** (51.74%).

At 0628fa3c2, [settling constructor operands](../../../decisions/2526_equality_constructor_operands.md)
after the equality proof lets the original Π section check. The full
mech_type_theories run accepted **176 of 227** files, rejected 51 and
left none incomplete. Four previously recorded paths still failed
(Presheaf and README under both CLayered and Layered). The four new
paths bring the cumulative figure to **180 of 227**.

Agda 2.8.0 accepted an aggregate import of the [four pinned inputs](sources.sha256)
with `--no-libraries` and both manifest roots, with warnings from
dependencies. The [16 individual checks](integration.tsv) gave identical
[output](checks.txt) in reference, cached, native and projection modes with
one job, compact diagnostics and default limits.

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
| `agda_unimath` | 2408 | 3071 | 78.41% |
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
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 6 | 9 | 66.67% |
| `ial` | 79 | 91 | 86.81% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 89 | 94 | 94.68% |
| `mech_type_theories` | 180 | 227 | 79.30% |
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
| `type_topology` | 793 | 1035 | 76.62% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **4,876** | **9,424** | **51.74%** |
