# Comparing universe compositions on a path boundary

[Decision 2308](../../../decisions/2308_universe_walls.md) changes
conversion of two partial systems. The [raw measurements](runs.tsv)
compare pinned OxCaml release builds on an Apple M5 Pro. Both builds
use 64053d2db with the same two tests added. cm0 uses the original
checker and cm2 includes the interval and system changes. Each row
runs a fresh `ag2o check --jobs 1 --include . --diagnostics compact FILE`.
Stdout matches byte for byte within each group. Four runs per build
alternate in ABBA and BAAB order on a shared machine.

* WallBatch repeats the two-wall test in elab_kan_primitives_test.ml
  with 512 distinct names. Each path compares `box p q` with its
  expanded right side and uses `box p q` as its constant body. Agda
  2.8.0 accepts this file. Mean user time rose from 35 to 40 ms
  at 10 ms timer resolution. Mean wall time fell 9.38%, retired
  instructions fell 0.40% and peak RSS fell 0.18%.
* Cubical f92da774 `Cubical/Algebra/Group/GroupPath.agda` exercises
  a larger path workload. Mean user time fell 1.44%, wall time fell
  12.93%, instructions fell 0.16% and peak RSS **rose 4.65%**.

Scheduling noise and the short first workload limit timing conclusions.
The failing CommRing.Properties input is excluded from equal-output timings.
