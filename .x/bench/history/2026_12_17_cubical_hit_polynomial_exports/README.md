# Re-exporting univariate HIT polynomials

The [additional roots](additions.txt) raise the cumulative lower bound from
[993](../2026_12_17_cubical_group_category/checked.txt) to [994 of 1,257](checked.txt)
(79.08%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The original UnivariateHIT.Base file imports UnivariatePolyHIT publicly
and checks the direct sum import. As a re-exporting root it contributes
zero local definitions. Agda 2.8.0 and all four modes at e7a895c49 checked
the source and its imports separately from the earlier
[UnivariatePolyHIT measurement](../2026_12_17_projected_calls/README.md).
The unit counted in this ledger is a source module.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
