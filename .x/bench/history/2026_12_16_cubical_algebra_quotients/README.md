# Checking algebras and integer quotients

The [additional roots](additions.txt) raise the cumulative lower bound from
[881](../2026_12_16_cubical_algebra_exports/checked.txt) to [884 of 1,257](checked.txt)
(70.33%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

For `IntMod` the checker was built from `64053d2db` with the universe
composition fix in `c8d031480` (decision 2309), before the concurrent
pragma warning change. The algebra umbrella and quotient integer ring
used the checker with the record export fix in `021553823` (decision 2310).
The umbrella has no declarations of its own and checks all imports.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
