# List polynomials over a commutative ring

The [additional roots](additions.txt) raise the cumulative lower bound from
[989](../2026_12_17_cubical_interval_columns/checked.txt) to [990 of 1,257](checked.txt)
(78.76%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The release build from [decision 2373](../../../decisions/2373_interval_columns.md)
checks all 100 local definitions after importing the univariate list
operations and their laws. The recorded runs used 474bc70b1 and the
interval column change, before the concurrent deferred call update.
Host contention varied between runs. The measurements record coverage
and do not rank the modes.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
