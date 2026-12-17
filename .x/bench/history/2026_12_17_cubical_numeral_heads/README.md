# Checking cohomology base points

The [additional roots](additions.txt) raise the cumulative lower bound from
[971](../2026_12_17_cubical_indexed_lambda/checked.txt) to [973 of 1,257](checked.txt)
(77.41%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

Numeral conversion can produce an integer constructor. Recognizing
its head lets the point equation solve the index of the zero class in
Groups.Unit. Groups.Connected imports that proof.

[Controls](controls.tsv) compare the reference checker on 2d70f602a
(gal3) and the constructor change (pt1), in ABBA order with matching
output. Mean wall time, user time, peak RSS and retired instructions
changed by -2.86%, -2.48%, -0.04% and -0.05% on ZCohomology.GroupStructure
and by -0.15%, -0.15%, less than 0.01% and less than 0.01% on
Algebra.Group.GroupPath. Two runs per build under varying host load do
not establish a speedup.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
