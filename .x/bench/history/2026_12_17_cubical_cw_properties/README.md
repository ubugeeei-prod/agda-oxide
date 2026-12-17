# Cubical CW properties and lifting

The [additional roots](additions.txt) raise the cumulative lower bound from
[1024](../2026_12_17_cubical_finite_presentation/checked.txt) to [1026 of 1,257](checked.txt)
(81.62%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release 65f3139e0 checked 49 definitions in `Cubical.CW.Properties`
and 28 in `Cubical.CW.Instances.Lift`. The four modes agree on both
counts. Each root is counted once, independently of the imported modules.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
