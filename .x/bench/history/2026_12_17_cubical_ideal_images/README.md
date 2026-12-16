# Checking surjective images of Cubical ring ideals

The [additional roots](additions.txt) raise the cumulative lower bound from
[956](../2026_12_17_cubical_local_and_image/checked.txt) to [958 of 1,257](checked.txt)
(76.21%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The [grouped eliminator change](../../../decisions/2334_grouped_eliminator.md)
lets the image proof use the path from a surjectivity witness. The Ring
module checks 94 definitions. The CommRing module checks two more.

The [ABBA controls](controls.tsv) compare the f6f90f6f5 release build
(`fg2`) and the grouped planner (`sur5`). All reference-mode outputs
matched. Mean retired instructions changed by −0.09% for Algebra/Ring/Ideal/Base
and +0.09% for Algebra/Group/GroupPath. Mean peak RSS changed by +0.20%
and +0.09%. Mean user time changed by −5.80% and +14.11%.
An [eight-run GroupPath repeat](repeat.tsv) in BAAB then ABBA order
measured +1.06% mean user time, +0.02% instructions and +0.01% RSS.
Other checks were running concurrently. Timings varied with load.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
