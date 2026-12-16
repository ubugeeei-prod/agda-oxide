# Record field exports

[Decision 2310](../../../decisions/2310_record_exports.md) changes how a
record module publishes the names in its body. [Raw runs](runs.tsv)
use pinned OxCaml release binaries on an Apple M5 Pro. Both use 4ae826ac5
with the regression test added. Only rc1 includes the fix. Each sample
is a fresh `ag2o check --jobs 1 --include . --diagnostics compact FILE`
in ABBA then BAAB order. Each input produced identical stdout across
all eight checks.

* RecordBatch declares one record R with a natural field named second
  and constructor mk. Each of 320 records S0 through S319 declares its
  own natural field second, defines `value : R` by `value = mk second`
  and opens R at value publicly. Both builds check 1,603 definitions.
  All samples used 10 ms of user time at the timer resolution. One
  50 ms baseline run accounts for the wall time difference. Mean peak
  RSS rose 0.06% and instructions fell 0.11%.
* Cubical f92da774 `Cubical/Algebra/Group/GroupPath.agda` showed mean
  wall time down 0.99%, user time down 1.62%, peak RSS up 0.09% and
  retired instructions down 0.01%. The timings overlap on a shared host.
