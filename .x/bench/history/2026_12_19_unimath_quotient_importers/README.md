# Five agda-unimath set quotient importers

## Additional projects

The [5,171 successes](current.txt) cover 54.87% of 9,424 paths.
All [5,166 previous paths](../2026_12_19_calf_sequential/current.txt) are retained.

Agda-unimath advances to **2,414 of 3,071**. All five entry points in
the [earlier replay](../2026_12_19_unimath_set_quotients_replay/README.md)
passed [all four modes](integration.tsv) after the
[projection dispatch change](../../../decisions/2661_retained_projection_calls.md).
The release checker used the production sources in `704f7e33b`, one
job, compact diagnostics, the manifest source root and default limits.
Each process checked a single file. The [definition counts](checks.txt)
agree for every file. The earlier replay of set-quotients itself adds
no path.

Agda 2.8.0 accepted the [same inputs](sources.sha256) in a separate
export with `--no-libraries` and the package flags `--without-K
--exact-split --no-import-sorts --auto-inline
--no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality
--no-postfix-projections`. Another importer, binary-functoriality-set-quotients,
still exhausts the checker budget in functoriality-set-quotients at
461:13 with the release sources in `0d0ef6585`.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,128 / 12,343** cumulative
successes (57.75%). The [previous counts](../2026_12_19_calf_sequential/README.md#pinned-inventory)
change only for the [new paths](additions.txt). This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 26 | 101 | 25.74% |
| `agda_calf` | 46 | 73 | 63.01% |
| `agda_core` | 25 | 25 | 100% |
| `agda_frp_js` | 0 | 33 | 0.00% |
| `agda_prelude` | 132 | 139 | 94.96% |
| `agda_unimath` | 2414 | 3071 | 78.61% |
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
| **All 47** | **5,171** | **9,424** | **54.87%** |
