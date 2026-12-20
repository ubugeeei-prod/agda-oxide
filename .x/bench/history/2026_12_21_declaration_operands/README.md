# Check every Cubical Mini source

## Additional projects

The [previous 5,823](../2026_12_21_graded_type_theory_hidden/current.txt) plus
[these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **5,825 of 9,424** (61.81%).

Cubical Mini reaches **546 of 546** at the pinned revision
`fba95bc9622375fa5920851f13e7492f1adaf36e`. Meta.Copattern checks
68 definitions. The README entrypoint has no local definitions and
checks the generated imports. The [reflection changes](../../../decisions/2970_declaration_operands.md)
allow both [original sources](sources.sha256) to check in
[all four modes](integration.tsv) with [identical counts](checks.txt).
They also passed ordinary Agda 2.8.0 in a separate export, in 198.13
and 614.96 seconds respectively. This is a different project from
upstream Cubical and the separate v0.9 pin.

### Full replay

In a clean export use the package's GNUmakefile targets
`gen-everythings check-everythings check-README` with
`EVERYTHINGS='runghc Everythings.hs'` (GHC 9.6.7).
These generate the 39 modules needed to reproduce the package build.
They do not add paths to the pinned inventory. [All 546 input hashes](replay.sha256)
match the original export in both workspaces. Their ordered digest
is `bdd5e4734ec7929ce96f9852d03bcf8c51d260e1166eb70636a5f7509428f2bc`.

The same OxCaml release binary checked the [whole package](replay.txt)
in reference mode with two jobs, compact diagnostics, the manifest
include directory and the package descriptor. Run the two new roots
separately with one job for the four-mode comparison. Keep all checking
limits at their defaults. Replay took 1,104.75 s of wall time,
2,007.70 s of user time and 1,955,217,408 bytes of maximum RSS.
The native suites and lint passed with
1,664 named cases. Reduced examples check both a direct and an applied
receiver and reject a false equality and an unexpected literal.

### Control

Every run checked 222 definitions in Meta.Record. The [declaration
control](controls.tsv) compares 51172fdbe and 08f0f5496 with operand
capture. Mean user time rose from 2.4875 to 2.5050 s and maximum RSS
from 160,661,504 to 160,710,656 bytes. [Combined controls](combined_control.tsv)
compare the earlier projection trial on 3dca91e3e with the replay
build on f0544b4d0 including decision 2962. Mean user time was 2.8050
and 2.7975 s, maximum RSS 160,382,976 and 160,186,368 bytes.
These are concurrent measurements across builds with other changes.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **7,783 / 12,343** cumulative
successes (63.06%). 17 projects have a success for every path.
The [previous counts](../2026_12_21_graded_type_theory_hidden/README.md#pinned-inventory)
change only for `cubical_mini`. This count spans multiple revisions.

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
| `agda_unimath` | 2684 | 3071 | 87.40% |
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
| `graded_type_theory` | 330 | 472 | 69.92% |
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
| `type_topology` | 837 | 1,035 | 80.87% |
| `x86_agda` | 5 | 10 | 50.00% |
| **All 47** | **5,825** | **9,424** | **61.81%** |
