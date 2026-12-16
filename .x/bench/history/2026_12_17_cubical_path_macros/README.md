# Inferring path macro endpoints in Cubical ideals and divisibility

The [additional roots](additions.txt) raise the cumulative lower bound from
[949](../2026_12_17_cubical_binomial/checked.txt) to [951 of 1,257](checked.txt)
(75.66%) on Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Earlier entries retain their original evidence.

The [planner change](../../../decisions/2333_applied_path_macros.md)
lets the next operand supply the missing endpoint of an applied macro.
On c9c0981df the failures were at FGIdeal line 466 and Divisibility
line 204. The four modes now check 498 and 146 definitions respectively.

The [controls](controls.tsv) alternate the release baseline `fold2`
(c9c0981df) and the revised `fg2` in ABBA order. Reference-mode output
was identical. For Algebra/CommRing/Ideal/Base and Tactics/NatSolver/Examples,
mean retired instructions changed by −0.05% and +0.03%, peak RSS by
+0.89% and −0.04%, and user time by −8.50% and +8.00%. The latter change
was from 0.50 to 0.54 seconds. Two runs per build under concurrent load
do not establish a speed change.

Each [measurement](integration.tsv) used a fresh release process on an
Apple M5 Pro, with the pinned OxCaml toolchain. Run from the Cubical root
with `ag2o check --jobs 1 --include . --eval-mode MODE --diagnostics compact FILE`.
The default budget is 100 million steps per module. Agda 2.8.0 checked the
[same sources](sources.sha256) in a separate archive with
`--no-default-libraries`.
