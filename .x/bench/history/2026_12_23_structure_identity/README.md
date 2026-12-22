# Check the structure identity application in Equality

## Additional projects

The [previous 6,522](../2026_12_23_recursive_all/current.txt)
plus [this path](additions.txt) bring the [cumulative count](current.txt)
to **6,523 of 9,424** (69.22%).

The [acceptance audit](../2026_12_22_agda_acceptance/README.md) lists
this path as accepted. Excluding the same 2,664 upstream rejections
leaves **6,523 / 6,760** (96.49%). The remaining 237 include 172
accepted and 65 undetermined files. Equality reaches **111 / 203**
(54.68%), with 30 accepted files and 62 upstream rejections left.

Release build `e2f3ee568` checked the [new root](additions.txt)
with [identical output](checks.txt) in [four fresh processes](integration.tsv).
The previous build `0ebc0d691` stopped at 266:12 when a
nested split was postponed again. See the [scope check](../../../decisions/3638_opaque_nested_splits.md)
and the [source checksum](sources.sha256).

With the pinned imports and default budgets, run from the repository
root for each of reference, cached, native and projection.

```sh
dir=.x/fixtures/git
rtk proxy ag2o check --jobs 1 --eval-mode "$mode" --diagnostics compact \
  --include "$dir/equality/src" --include "$dir/standard_library/src" \
  "$dir/equality/src/Univalence-axiom/Isomorphism-is-equality/Structure-identity-principle.agda"
```

## Agda replay

Agda 2.8.0 exited successfully in 199.46 seconds with a maximum
resident size of 2,027,585,536 bytes. Extract the `src` directories
and library descriptors from the Equality and standard library
revisions in [the inventory](projects.tsv) into separate clean
directories. Put the absolute path to `standard-library.agda-lib`
on the only line of a private library list. Run from the extracted
Equality directory so that each library supplies its own options.

```sh
rtk proxy agda --library-file="$libraries" --no-default-libraries \
  src/Univalence-axiom/Isomorphism-is-equality/Structure-identity-principle.agda +RTS -M4700m -RTS
```

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,485 / 12,343** cumulative
successes (68.74%). The [previous counts](../2026_12_23_recursive_all/README.md#pinned-inventory)
are unchanged outside Equality. This count spans multiple revisions.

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
| `agda_unimath` | 3025 | 3071 | 98.50% |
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
| `equality` | 111 | 203 | 54.68% |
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
| `type_topology` | 993 | 1,035 | 95.94% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **6,523** | **9,424** | **69.22%** |
