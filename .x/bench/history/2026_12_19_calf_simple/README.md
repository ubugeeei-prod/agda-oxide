# Cost steps under coinductive projections in Calf

## Additional projects

The [5,179 successes](current.txt) cover 54.96% of 9,424 paths.
All [5,178 previous paths](../2026_12_19_unimath_lower_reals/current.txt) are retained.

Agda Calf advances to **47 of 73** with Examples.Amortized.Simple.
The [projection rule change](../../../decisions/2664_projected_rewrite_receivers.md)
allows the quit and next observations to follow a cost step. The release
checker previously failed at 62:25. Agda 2.8.0 checked the
[same source](sources.sha256) in a separate export with `--no-libraries
--prop --guardedness` and the Calf and standard library roots.

Each [fresh release process](integration.tsv) reported the same
[52 definitions](checks.txt) with one job, compact diagnostics, those
include roots and default limits. The [two ABBA controls](controls.tsv)
checked Examples.Sorting.Sequential.MergeSort.Merge in reference mode,
returning 154 definitions in all eight runs. A uses the production sources
in `29cc755ec`, B adds this change. Mean user time was 4.308 s for A and
4.165 s for B. Peak RSS was 336,461,824 and 335,200,256 bytes respectively.
Other checks ran concurrently, so this is a regression check only.
The previous 46 Calf paths also produced identical checked paths and
definition counts in a reference replay in batches of up to 18.

The parameterized DynamicArray remains unsupported. The pinned Queue
also fails in Agda 2.8.0 with WrongNamedArgument at 111:72.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,136 / 12,343** cumulative
successes (57.81%). The [previous counts](../2026_12_19_unimath_lower_reals/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 47 | 73 | 64.38% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 132 | 139 | 94.96% |
| `agda_unimath` | 2421 | 3071 | 78.83% |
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
| `cubical_mini` | 259 | 546 | 47.44% |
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
| `mech_type_theories` | 227 | 227 | 100% |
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
| **All 47** | **5,179** | **9,424** | **54.96%** |
