# Cubical free abelian group

The [additional roots](additions.txt) raise the cumulative lower bound from
[1005](../2026_12_17_cubical_rational_order/checked.txt) to [1006 of 1,257](checked.txt)
(80.03%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release 56a325dce includes the [point endpoint change](../../../decisions/2385_point_endpoints.md). The original FreeAbGroup module passes both the inverse section and the identity path for Free→ℤFin. All four modes check 120 local definitions. Consumers count only after their own checks.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
