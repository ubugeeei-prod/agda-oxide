# TypeTopology after retained calls

[Cumulative list](current.txt) · [Additions](additions.txt)

## Additional projects

The [previous 3,847](../2026_12_16_unrecorded_passes/current.txt) plus
241 newly accepted paths bring the total to **4,088 of 9,424** (43.38%).
TypeTopology rises from 511 to **751 of 1,035**. `UF/Size.lagda`, which
432 unchecked modules imported, now checks after the
[retained call comparison](../../../decisions/2275_unique_retained_calls.md)
and the [open level atoms](../../../decisions/2252_open_level_atoms.md)
change. The [nested closed arguments](../../../decisions/2277_nested_closed_arguments.md)
and [Level binder types](../../../decisions/2278_level_binder_types.md)
fixes add `Locales/CompactRegular.lagda` and
`TypeTopology/WeaklyCompactTypes.lagda` and their dependents. One further
path is a graded-type-theory modality instance.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 17 | 101 | 16.83% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1943 | 3071 | 63.27% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.62% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 31 | 75 | 41.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 298 | 472 | 63.14% |
| `hott_agda` | 21 | 341 | 6.16% |
| `hott_game` | 11 | 32 | 34.38% |
| `hott_intro` | 13 | 50 | 26.00% |
| `hott_intro_agda` | 18 | 101 | 17.82% |
| `hott_uf` | 3 | 9 | 33.33% |
| `ial` | 66 | 91 | 72.53% |
| `kitcat` | 91 | 360 | 25.28% |
| `learn_you_an_agda` | 2 | 2 | 100% |
| `licata_hott` | 10 | 306 | 3.27% |
| `logrel_mltt` | 88 | 94 | 93.62% |
| `mech_type_theories` | 61 | 227 | 26.87% |
| `miller` | 16 | 35 | 45.71% |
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
| `type_topology` | 751 | 1035 | 72.56% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **4,088** | **9,424** | **43.38%** |

## Sweeps

Each sweep ran `nix run .#x -- corpus --fixture NAME --jobs 30` on a
Blacksmith Testbox with 32 vCPUs, so each check used the dev-profile
executable built from the synced tree. TypeTopology ran at `6a2ddcc29`
with the two parser and binder fixes. It accepted 751 paths, rejected 91
and left 193 at the collector's time limit. Every other additional project
except agda-unimath and 1Lab ran at `a2c28381c` and added the graded path.
A timeout does not remove a recorded path.

That second sweep also showed 50 recorded stdlib-classes and stdlib-meta
paths stopping in `Class/Monad/Core.agda`. A bisection found the cause in
`95a9191dd`, and `9fcf2138e` restored them. The paths stay counted. IAL and
HoTT-Agda paths are counted with explicit roots, and Cubical Categorical
Logic with other Cubical versions, so their rejections under the pinned
library files are expected.
