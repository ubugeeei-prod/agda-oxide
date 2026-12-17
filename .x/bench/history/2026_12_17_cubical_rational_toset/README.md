# Cubical rational toset and pseudolattice

The [additional roots](additions.txt) raise the cumulative lower bound from
[1010](../2026_12_17_cubical_rational_strict_order/checked.txt) to [1012 of 1,257](checked.txt)
(80.51%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release a1495a202 checked all 12 definitions in the toset instance and the single definition in the pseudolattice instance. These runs use the [named where change](../../../decisions/2386_named_where_uses.md).

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
