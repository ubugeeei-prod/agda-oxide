# Cubical bouquet public imports

The [additional roots](additions.txt) raise the cumulative lower bound from
[1030](../2026_12_17_cubical_bouquet_fundamental_group/checked.txt) to [1031 of 1,257](checked.txt)
(82.02%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release 8ed2050e4 checked the umbrella module
`Cubical.HITs.Bouquet` with its actual imports in all four modes.
It adds no local definitions. Count this file once as a checked
root. The underlying fundamental group proof has separate evidence.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
