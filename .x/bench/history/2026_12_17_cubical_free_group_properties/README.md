# Cubical free group induction

The [additional roots](additions.txt) raise the cumulative lower bound from
[994](../2026_12_17_cubical_hit_polynomial_exports/checked.txt) to [995 of 1,257](checked.txt)
(79.16%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Inlining paths at interval points](../../../decisions/2377_inline_path_points.md)
makes the decrease in the truncation clause of `elimProp` visible.
All four modes checked 64 definitions. This run used 01de7e085 with
[the endpoint selection change](../../../decisions/2378_ordinary_interval_arguments.md),
before the concurrent canonical call optimization. Only the properties
module is counted here. Its importers need separate checks.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
