# Bound termination scans of retained arguments

## Additional projects

The [previous 5,764](../2026_12_21_pruned_families/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,766 of 9,424** (61.18%).

Agda-unimath reaches **2,652 of 3,071**. Agda 2.8.0 accepted the
[pinned sources](sources.sha256) with `--double-check`.
[All four modes](integration.tsv) agree on [31 and 10 definitions](checks.txt).
Reference checks with the [bounded scan](../../../decisions/2953_retained_termination.md) took 21.60 and
22.04 s with peak RSS 1,619,787,776 and 1,644,871,680 bytes.
Earlier runs at 777d40140 hit an external memory guard after 247.90 and
251.32 s with peak RSS 6,092,963,840 and 5,573,001,216 bytes respectively.
Both earlier results remain incomplete.

[Alternating reference runs](controls.tsv) of the release builds on
`synthetic-homotopy-theory.descent-data-equivalence-types-over-pushouts`
returned 28 definitions each time. From A (4ca74edc5) to B (this change)
mean user time went from 8.905 to 8.865 s and maximum RSS from 562,561,024
to 509,739,008 bytes. Mean elapsed time rose from 9.27 to 11.895 s
under concurrent load.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,724 / 12,343** cumulative
successes (62.58%). 16 projects have a success for every path.
The [previous counts](../2026_12_21_pruned_families/README.md#pinned-inventory)
change only for `agda_unimath`. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 50 | 73 | 68.49% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 139 | 139 | 100.00% |
| `agda_unimath` | 2652 | 3071 | 86.36% |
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
| `cubical_mini` | 544 | 546 | 99.63% |
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 319 | 472 | 67.58% |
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
| `standard_library_meta` | 56 | 75 | 74.67% |
| `stlc_to_cps` | 1 | 1 | 100% |
| `system_f` | 0 | 9 | 0.00% |
| `system_f_omega` | 17 | 17 | 100% |
| `type_topology` | 823 | 1,035 | 79.52% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,766** | **9,424** | **61.18%** |
