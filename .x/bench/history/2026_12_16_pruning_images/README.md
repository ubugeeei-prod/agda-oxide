# Pruning at a fresh function argument

[Decision 2229](../../../decisions/2229_pruning_images.md) · [Source](../../../../agda-oxide/semantics/core/unify/unify_variance.ml) · [Cumulative list](current.txt)

## Additional projects

The [previous 3,824](../2026_12_16_pointwise_path_domains/README.md) plus 1 newly verified paths
bring the total to **3,825 of 9,424** (40.59%).

## Coverage by project

Group the [unique checked paths](current.txt) by the fixture directory
under `.x/fixtures/git`. Totals use each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.
The counts are cumulative lower bounds. Zero means no verified path
in this list. It does not classify the cause of a failed or untried check.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 15 | 101 | 14.85% |
| `agda_calf` | 9 | 73 | 12.33% |
| `agda_core` | 21 | 25 | 84.00% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 89 | 139 | 64.03% |
| `agda_unimath` | 1943 | 3071 | 63.27% |
| `agdarsec` | 27 | 27 | 100% |
| `algebraic_graphs` | 12 | 12 | 100% |
| `aopa` | 10 | 64 | 15.63% |
| `books` | 1 | 1 | 100% |
| `cart_cube` | 4 | 63 | 6.35% |
| `categories` | 19 | 157 | 12.10% |
| `cedille` | 0 | 50 | 0.00% |
| `club` | 25 | 75 | 33.33% |
| `cs410_14` | 2 | 48 | 4.17% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 77 | 546 | 14.10% |
| `equality` | 34 | 203 | 16.75% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 297 | 472 | 62.92% |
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
| `mech_type_theories` | 60 | 227 | 26.43% |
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
| `type_topology` | 511 | 1035 | 49.37% |
| `x86_agda` | 0 | 10 | 0.00% |
| **All 47** | **3,825** | **9,424** | **40.59%** |

## Verification

The [new path](additions.txt) brings graded-type-theory to **297 of
472**. It needs both the [capture fix](../../../decisions/2228_branch_captures.md)
and the fresh argument comparison. All four modes checked 601 definitions
at `44db916ea`.

## Paired comparisons

Compare release builds on 5040581c0 with OxCaml 5.4.0+ox on a shared
Apple M5 Pro. Use the `MapImage` case in the
[specification](../../../../agda-oxide/semantics/core/unify/unify_metavariables.agda)
in a module with just the Nat and Equality imports. Add a parameter
`u` before `n` to the last proof and replace both endpoints' final
argument `block n (f n)` with `block u (f u)`. This lets the baseline
drop the argument by the absence of `u`. Repeat that equality 256 times
under distinct names. Agda 2.8.0 double-checked the resulting module.

Run `/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
either one such module or eight differently named copies in one process.
Alternate process order across eight pairs per comparison. Every pair
had identical stdout and 261 checked definitions per input.

| Input and strategy | Mean wall (s) | Mean user (s) | Mean peak RSS (bytes) | Mean instructions |
| --- | ---: | ---: | ---: | ---: |
| [One, eager](cost.csv) | 0.03125 → 0.02500 | 0.010 → 0.010 | 26,820,608 → 26,789,888 | −0.57% |
| [Eight, eager](larger.csv) | 0.16375 → 0.16750 | 0.13125 → 0.13500 | 36,544,512 → 36,200,448 | +2.59% |
| [Eight, fallback](alt.csv) | 0.21500 → 0.19875 | 0.14625 → 0.15625 | 36,579,328 → 37,068,800 | +1.89% |

`before2` is the baseline. The initial `trial` opened the map before
trying ordinary pruning. The retained `alternate` retries only if that
pruning leaves the original hole unsolved. On a single equality the
first successful budget went from 894 to 920 steps in the eager version
and 911 with the fallback. The extra inference has a cost. The fallback
wall mean includes a 0.44 s baseline outlier and does not establish a
speedup.

The previously rejected example with `n` in place of `u` accepts at 931
steps and exhausts its budget at 930 in every mode. The full package
input formerly failed, so its successful runs measure coverage only.

[All four evaluators](samples.tsv) accepted the unmodified extraction
properties at graded-type-theory `fbe73619` with standard library
`2a5a0dec`, one job, default budgets and explicit package and stdlib
source roots. The pinned Agda 2.8.0 check also passed with the
project's library file.
