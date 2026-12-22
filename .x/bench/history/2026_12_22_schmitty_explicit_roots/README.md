# Check both Schmitty parsers with explicit source roots

## Additional projects

The [previous 6,516](../2026_12_22_cast_deterministic/current.txt)
plus [these 2 paths](additions.txt) bring the [cumulative count](current.txt)
to **6,518 of 9,424** (69.16%).

The [acceptance audit](../2026_12_22_agda_acceptance/README.md) excludes
2,664 files and retains 65 undetermined files. Both additions were in
its accepted set. The additional projects now reach **6,518 / 6,760**
(96.42%) with 177 accepted and 65 undetermined files left to check.
Schmitty reaches **22 / 48** (45.83%) overall and **22 / 22** among
accepted files.

At `0d71efa48` the release checker produced identical [results](checks.txt)
in [four modes](integration.tsv) with default limits. Run each file
separately from the repository root using the following command.

```sh
dir=.x/fixtures/git
rtk proxy ag2o check --no-libraries --jobs 1 --eval-mode "$mode" \
  --diagnostics compact --include "$dir/schmitty/src" \
  --include "$dir/schmitty/extra" --include "$dir/standard_library/src" \
  --include "$dir/agdarsec/src" "$file"
```

Agda 2.8.0 checked the [same files](sources.sha256) in a fresh export
of Schmitty `6eb56061a`, standard-library `2a5a0dec0` and agdarsec
`28c5233e9`. From the Schmitty directory, run the following with
relative paths. Both processes exited zero with dependency warnings
about unsupported indexed matches.

```sh
rtk proxy agda --no-libraries -i src -i extra -i ../standard_library/src \
  -i ../agdarsec/src "$file"
```

See [decision 3590](../../../decisions/3590_schmitty_explicit_roots.md)
for the effect of library discovery.

## Pinned inventory

The [52 pinned projects](projects.tsv) have **8,480 / 12,343** cumulative
successes (68.70%). The [previous counts](../2026_12_22_cast_deterministic/README.md#pinned-inventory)
are unchanged outside Schmitty. This count spans multiple revisions.

## Coverage by project

The counts are cumulative lower bounds over each project's
[manifest](../../../fixtures/manifest.json) roots and source extensions.

| Fixture | Checked | Total | Coverage |
| --- | ---: | ---: | ---: |
| `abstract_binding_trees` | 36 | 101 | 35.64% |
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
| `equality` | 107 | 203 | 52.71% |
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
| **All 47** | **6,518** | **9,424** | **69.16%** |
