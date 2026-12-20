# Check the construction and exports of the Rezk completion

The [two files](additions.txt) raise cumulative upstream Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f from
[1,047](../2026_12_20_cubical_zariski_universal_property/checked.txt)
to [1,049 of 1,257](checked.txt) (83.45%). The pinned inventory
is unchanged.

[Eight fresh processes](integration.tsv) used the OxCaml release
build with the change in 881b9c5cb. Each ran `check` with one job,
compact diagnostics, the default budget and `--include .`. Other
checks ran concurrently. All four evaluation modes checked 103
definitions for Construction and both public imports for the
[entry module](../../../decisions/2880_rezk_completion.md). Agda 2.8.0 accepted the same
[sources](sources.sha256) using `--no-default-libraries -i .`
in a separate export.
