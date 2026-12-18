# Checking homeomorphisms and lattice isomorphisms

## Additional projects

The [previous 4,918](../2026_12_19_locale_sip/current.txt) and [two new paths](additions.txt)
bring the [cumulative count](current.txt) to **4,920 of 9,424** (52.21%).
TypeTopology now accounts for 797 of 1,035 files.

The [two structure identity results](../2026_12_19_locale_sip/README.md)
are dependencies of `Locales.ContinuousMap.Homeomorphism-Properties`
(297 definitions) and `Locales.DistributiveLattice.Isomorphism-Properties`
(151 definitions). Checking `Locales.StoneDuality.ForSpectralLocales` still
stops at line 355 in `Locales.Spectrality.LatticeOfCompactOpens-Duality`.
Neither of those last two paths is counted.

Agda 2.8.0 accepted both [sources](sources.sha256) in a separate export of
TypeTopology at `db9692d2733ffa5dca6256b6ad35e61cc53ccce3` with
`--no-default-libraries -i source` and the original library flags.
Fresh release processes built at `03ade9483` checked each path with
`ag2o check --jobs 1 --include .x/fixtures/git/type_topology/source
--eval-mode MODE --diagnostics compact FILE` and default limits.
The [eight measurements](integration.tsv) gave identical [output](checks.txt)
in reference, cached, native and projection modes. Other checks ran concurrently.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **6,877 / 12,343** recorded
successes (55.72%). Fourteen projects have a success for every path.
Of the remaining 5,466 paths, some [also fail the pinned Agda check](../../../decisions/2559_pinned_source_acceptance.md).

The corpus collector's checkout and source selection checks passed for
all 52 Git links, revisions, roots and extensions. All 4,920 additional
paths are distinct members of that inventory. The [first five projects](../2026_12_18_pinned_inventory/README.md)
retain their earlier 1,957 successes. This cumulative total combines
checks from different revisions. The four new TypeTopology paths comprise
the [two structure identity proofs](../2026_12_19_locale_sip/checks.txt)
and [their two consumers](checks.txt).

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
| `type_topology` | 797 | 1035 | 77.00% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **4,920** | **9,424** | **52.21%** |
