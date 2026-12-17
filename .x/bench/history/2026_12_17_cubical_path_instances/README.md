# Resolving instances before path reflection

The [additional roots](additions.txt) raise the cumulative lower bound from
[981](../2026_12_17_cubical_exposed_faces/checked.txt) to [982 of 1,257](checked.txt)
(78.12%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

[Decision 2366](../../../decisions/2366_path_macro_instances.md) records
the change in macro scheduling. The previous check stopped at line 50
while inferring the sort of the reflected goal. All nine definitions now
check. The standalone CommRingSolver.Examples benchmark was unsuitable
as a positive control because its dependency CommAlgebra.Univalence
exhausted the step limit on the baseline.

Use the new head operand test with target 0, change the module to
Cubical.Demo and replace `step point` by `step 0` for a common successful
control. Pass Cubical/Demo.agda repeatedly to one reference process.
Compare main18q (9a03af341) with inst18q on a shared machine. All outputs
matched. The [first two pairs of 80 checks](controls.tsv) used 5.0% more
user CPU, 27.57% more elapsed time and 0.30% more retired instructions on
average. In [12 pairs of 20 checks](repeat.tsv), mean user CPU fell 1.26%,
elapsed time rose 4.31%, maximum RSS rose 0.29% and retired instructions
rose 0.02%. The host was concurrently compiling other projects.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
