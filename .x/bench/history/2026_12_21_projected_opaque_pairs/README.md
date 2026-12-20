# Check projected results of opaque pair operations

## Additional projects

The [previous 5,928](../2026_12_21_small_cauchy_composition/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,929 of 9,424** (62.91%).

Agda Unimath reaches 2,741 of 3,071. Agda 2.8.0 accepted
[addition of lower Dedekind reals](sources.sha256) with double
checking in 17.04 s. At 14212b8c6 with this change, the release
checked [36 definitions](checks.txt) in [each mode](integration.tsv)
with one job, compact diagnostics and the default limits.
The combined release at 2ba24bf20 with the same change checked
both lower and upper addition with 36 definitions each in reference
mode. Lint and 1,485 named native cases passed.

The [automorphisms control](automorphisms.tsv) checked 20 definitions.
Mean user CPU went from 1.2175 to 1.2425 s and maximum RSS from
158,203,904 to 158,367,744 bytes. In the [combined comparison](controls.tsv)
against d392113ce, Function-universe checked 1,495 definitions.
Mean user CPU went from 3.1125 to 3.1225 s and maximum RSS from
277,692,416 to 277,594,112 bytes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,887 / 12,343** cumulative
successes (63.90%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_small_cauchy_composition/README.md#pinned-inventory)
change only for `agda_unimath`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 27 | 101 | 26.73% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2741 | 3071 | 89.25% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 24 | 50 | 48.00% |
| `club` | 48 | 75 | 64.00% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 546 | 546 | 100.00% |
| `equality` | 85 | 203 | 41.87% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 349 | 472 | 73.94% |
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
| `schmitty` | 20 | 48 | 41.67% |
| `scope` | 14 | 14 | 100% |
| `standard_library_classes` | 98 | 98 | 100% |
| `standard_library_meta` | 57 | 75 | 76.00% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 861 | 1,035 | 83.19% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,929** | **9,424** | **62.91%** |
