# Delaying functions taken from records

[Decision 3855](../../../decisions/3855_delayed_field_applications.md).
Release builds on 32-vCPU testboxes, one job per process. The base is `54b159044`
for ordinary files and `5c344ccaa` for the paired Cubical times. Cubical is
`f92da774`.

`Cubical.Categories.Instances.CommRings` now checks, in 31 s of CPU time and
2.0 GB. Before, it ran out of steps. This moves Cubical from
[1,070](../2026_12_23_cubical_abbreviated_types/README.md) to 1,071 of 1,257
(85.20%).

**Regressions.** The 1,066 modules recorded as checked on 23 December are 218
modules and their imports. All 218 passed. The four added since then passed on
their own. The other 186 recorded as remaining still fail or reach a 75-second
limit. Of the 21 modules that need `CommRings`, 19 now stop at
`Algebra.CommRing.Localisation.Base`, line 116.

**Time.** In one paired run of the 218 modules, with an earlier build of this
change, total CPU time went from 2,626 s to 2,599 s. Six modules looked at least
20% slower there. Run again with both builds side by side, these six differed
by -5% to +4%. `Algebra.CommAlgebra.AsModule.FreeCommAlgebra` went from 28.4 s
to 13.5 s in the single paired run.

**Ordinary files.** Output was equal on all 187 files of a sample of 211 that
finished under both builds. Instructions over 24 of them changed by +0.01% in
total, with single files between -0.28% and +0.11%.
