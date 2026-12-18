# Coverage of absurd clauses with hidden indices

## Additional projects

The [5,090 successes](current.txt) cover 54.01% of 9,424 paths.
All [5,089 previous paths](../2026_12_19_cubical_mini_nat_order/current.txt) are retained.

Club advances from 39 to 40 of 75 paths. Agda 2.8.0 accepted
[the original file](sources.sha256) with the pinned standard library.
After the [coverage change](../../../decisions/2634_absurd_index.md),
all [four release modes](integration.tsv) [checked](checks.txt)
59 definitions in GoedelsT-SKK. A reference replay with the same build
accepted all 39 prior paths.

The [paired controls](controls.tsv) checked Club's STLC TypeCheck
in reference mode with one job. A used the singleton continuation build
with field pruning and B included the intervening instance ordering fix
and the coverage change on top of `3d6cacd6f`. Both checked 28 definitions
in 0.19 s of user time per run. Maximum RSS was 44,613,632 versus
44,548,096 bytes.

Separately, the rigid continuation build reproduced the
[1,571 previous results](../2026_12_19_graded_examples/replay_bda975155.tsv)
for all 14 complete projects in four modes. The table was byte-identical
(SHA-256 `86c625529c05a46b0d748052eb19c25e01f18c5950e1736dbca6610ff593206c`).
Two standard library batches of up to 120 paths exhausted the source
byte budget. Rechecking the remaining 66 in groups of at most 24
completed the replay with the same limits.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,047 / 12,343** cumulative
successes (57.09%). The [previous counts](../2026_12_19_cubical_mini_nat_order/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 41 | 73 | 56.16% |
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
| `club` | 40 | 75 | 53.33% |
| `cs410_14` | 15 | 48 | 31.25% |
| `cs410_17` | 8 | 24 | 33.33% |
| `cubical_categorical_logic` | 67 | 404 | 16.58% |
| `cubical_mini` | 196 | 546 | 35.90% |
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
| **All 47** | **5,090** | **9,424** | **54.01%** |
