# Inspect completed calls blocked on the same opaque definition

Compare release executables built from `55988e3ae` (base219n)
and that revision with this change (uq219n). Run the reference
checker with one job, compact diagnostics and the default limits.
The [ABBA controls](controls.tsv) include the pinned TypeTopology
Locales.PerfectMaps with 399 definitions. Mean user time changed
from 1.545 to 1.530 s, elapsed from 1.720 to 1.815 s, peak RSS
from 150,585,344 to 150,536,192 bytes. Retired instructions rose
by 0.14%. These samples do not establish a wall time improvement.

The small source controls pass a function and its eta expansion
to a map which iterates argument duplication over an opaque
selection. Six and thirteen iterations both check nine definitions.
Changing the second function fails. All four evaluators on both
builds agree with Agda 2.8.0 double checking. The short runs are
near the CPU timer resolution. The direct test measures the
difference in work. For eight duplications, a completed call
takes fewer than 64 steps in either direction while an unfinished
one still takes more than 64.

Lint and 2,423 named cases passed.
