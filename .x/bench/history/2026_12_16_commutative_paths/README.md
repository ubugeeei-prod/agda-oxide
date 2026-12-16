# Checking paths of commutative rings

The [additional roots](additions.txt) raise the cumulative lower bound from
[875](../2026_12_16_ring_clients/checked.txt) to [877 of 1,257](checked.txt)
(69.77%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2309](../../../decisions/2309_universe_walls.md) addresses the
endpoint comparison at CommRing.Properties line 363. Both this module
(246 definitions) and its re-export in CommRing pass in all four modes.
Measurements use 64053d2db plus the checker change in c8d031480,
before the concurrent usage warning scan update. The combined build
also passed 3,083 tests, including the new endpoint regressions.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
