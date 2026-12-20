# Avoid expanding closed proof terms during instance retries

## Additional projects

The [previous 5,840](../2026_12_21_graded_type_theory_definition_validity/current.txt) plus
[this path](additions.txt) bring the [cumulative count](current.txt)
to **5,841 of 9,424** (61.98%).

TypeTopology reaches 838 of 1,035. At 49d85131f the memory guard
stopped DedekindReals.Order at 2,066,939,904 bytes of RSS. The
[change](../../../decisions/2978_instance_dependencies.md) checked its 171 definitions in 11.06 s at
258,506,752 bytes in the isolated reference build.

The [pinned source](sources.sha256) passed Agda 2.8.0 in ordinary
package mode. The separate double check remains blocked as in
decision 2441. The integrated build checked the [same definitions](checks.txt)
in [four modes](integration.tsv) using the original descriptor,
one job, compact diagnostics and the usual limits. Lint and 1,270
named cases passed. A later build at d15ea4faa with the same changes
also passed 1,368 cases and checked Order in reference mode.

[Alternating reference runs](controls.tsv) compare 49d85131f before
and after both changes. DedekindReals.Type checked 209 definitions
each time, with mean user time 7.555 to 5.000 s and mean maximum
RSS 436,830,208 to 224,100,352 bytes. Locales.PatchLocale checked 810
definitions, 2.955 to 2.815 s and 230,383,616 to 225,026,048 bytes.
Rationals.Extension and the rationals index still reach the checking
limit.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,799 / 12,343** cumulative
successes (63.19%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_graded_type_theory_definition_validity/README.md#pinned-inventory)
change only for `type_topology`. This count spans multiple revisions.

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
| `agda_unimath` | 2689 | 3071 | 87.56% |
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
| `equality` | 83 | 203 | 40.89% |
| `from_nothing` | 6 | 7 | 85.71% |
| `generic_syntax` | 1 | 60 | 1.67% |
| `gentle_reflection` | 0 | 2 | 0.00% |
| `graded_type_theory` | 339 | 472 | 71.82% |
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
| `type_topology` | 838 | 1,035 | 80.97% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,841** | **9,424** | **61.98%** |
