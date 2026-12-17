# Cubical rational order and proset

The [additional roots](additions.txt) raise the cumulative lower bound from
[1003](../2026_12_17_cubical_free_group_normal_forms/checked.txt) to [1005 of 1,257](checked.txt)
(79.95%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release a1495a202 includes the [named where fix](../../../decisions/2386_named_where_uses.md). Data.Rationals.Order previously stopped at the first pair pattern in the local relation. Its 131 definitions and the proset instance now check in each mode.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
