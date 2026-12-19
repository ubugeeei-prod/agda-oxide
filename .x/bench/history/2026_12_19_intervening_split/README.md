# Dependent record fields in Mint.Soundness.Pi

## Additional projects

The [5,100 successes](current.txt) cover 54.12% of 9,424 paths.
All [5,099 previous paths](../2026_12_19_cubical_mini_inline_containers/current.txt) are retained.

Mech-type-theories advances from 220 to 221 of 227 cumulative paths.
Agda 2.8.0 accepted [the pinned source](sources.sha256) for
Mint.Soundness.Pi and the Mint.README import tree in an export with
the standard library. With [rewritten fields preserved](../../../decisions/2647_intervening_split.md)
through another split, [all four modes](integration.tsv) [checked](checks.txt)
492 definitions. Mint.Soundness.Nat still fails at the second rewrite.
The previous 220 paths matched the union of 215 reference replays at
`a3886c7dc`, Mint.Example at `d7cda188f` and the [four recovered
presheaf paths](../2026_12_19_presheaf_instances/README.md).

The [alternating controls](controls.tsv) checked MLTT.Completeness.Nat
with one job in reference mode. A used `4971ed53c` with the presheaf and
quotation fixes. B used `7aa9a4a0f` plus this change. All eight runs
reported 440 definitions. Mean user CPU was 5.3200 and 5.2475 seconds.
Maximum RSS was 477,003,776 and 476,233,728 bytes. Other checks ran
concurrently. This comparison includes intervening warning changes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,057 / 12,343** cumulative
successes (57.17%). The [previous counts](../2026_12_19_cubical_mini_inline_containers/README.md#pinned-inventory)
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
| `cubical_mini` | 204 | 546 | 37.36% |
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
| `mech_type_theories` | 221 | 227 | 97.36% |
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
| **All 47** | **5,100** | **9,424** | **54.12%** |
