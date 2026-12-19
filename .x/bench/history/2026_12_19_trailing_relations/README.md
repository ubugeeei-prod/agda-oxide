# Use the domain of a trailing relation section

The [section check](../../../decisions/2811_trailing_relations.md) moves Cubical Mini's Data.Nat.Order.Base
past the failed instance at line 232. Reflection at line 240 still
fails. No package counts change.

[Eight fresh processes](controls.tsv) checked Data.Nat.Solver with
79 definitions in reference mode, one job, compact diagnostics and
default limits on the public export. A is 0e617be48 and B adds this
change. Mean user time rose from 3.685 to 3.713 s and maximum RSS
from 190,218,240 to 190,971,904 bytes. The runs shared the machine
with package checks. Fifteen elaboration suites and the lint alias
passed on the release build.
