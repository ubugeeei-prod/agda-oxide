# Determinants over a commutative ring

The [additional roots](additions.txt) raise the cumulative lower bound from
[987](../2026_12_17_cubical_polynomial_endpoints/checked.txt) to [988 of 1,257](checked.txt)
(78.60%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The release checker in [decision 2371](../../../decisions/2371_mapped_lambda.md)
accepted all 158 local definitions in each mode, including the proof at
line 601 that previously failed during reflection. The same process
controls and timing caveats as in that decision apply.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
