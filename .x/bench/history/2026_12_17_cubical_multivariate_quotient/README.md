# Checking multivariate polynomial rings and quotients in Cubical

The [additional roots](additions.txt) raise the cumulative lower bound from
[962](../2026_12_17_cubical_graded_fields/checked.txt) to [964 of 1,257](checked.txt)
(76.69%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

At 0b40338e6 the graded polynomial construction reaches PolyCommRing.
The ring module reports 53 definitions and the quotient reports nine
in each evaluator. These runs include the imports from source. The
notation modules have separate checks and are outside this increment.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
