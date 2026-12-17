# Cubical free groupoid entry module

The [additional roots](additions.txt) raise the cumulative lower bound from
[999](../2026_12_17_cubical_rational_properties/checked.txt) to [1000 of 1,257](checked.txt)
(79.55%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Release e16e3dd59 verified the public entry module and its imports in all four modes. It re-exports existing results and declares no local definitions. The count tracks distinct source files.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
