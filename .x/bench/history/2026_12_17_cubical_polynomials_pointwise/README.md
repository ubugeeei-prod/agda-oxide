# Checking commutative algebra polynomials and pointwise instances

The [additional roots](additions.txt) raise the cumulative lower bound from
[946](../2026_12_17_reexported_fields/checked.txt) to [948 of 1,257](checked.txt)
(75.42%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The release build at 584c7528b checked the polynomial module (6 definitions)
and pointwise instances (42). The polynomial root previously exhausted
the budget in its imports. Two polynomial timings include long periods
of host suspension. Use the results for coverage, not elapsed comparisons.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
