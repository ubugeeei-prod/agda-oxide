# Lossy unification and path inference

The [path rule](../../../decisions/1084_path_under_binder.md) handles an
outer coordinate under a later binder. The
[optional call comparison](../../../decisions/1085_lossy_unification.md)
retains function arguments for solving. The chapter 39 cases moved
from 981 to 985 agreements across the 1,067-case suite.

## Performance control

Compare 8c119431 with both changes on Apple Silicon using the pinned
OxCaml compiler. Check Cubical.HITs.FiniteMultiset.Properties and
Cubical.HITs.S2.Base at f92da774 in that order in a single invocation
with one job, reference evaluation and compact diagnostics. The sources
do not enable lossy unification. Discard a warm-up pair and alternate
build order for [eight pairs](pairs.csv). Output matched byte for byte
on every pair, with 52 and four definitions respectively.

| Median | Before | After |
| --- | ---: | ---: |
| Wall seconds | 3.510 | 3.215 |
| User seconds | 1.190 | 1.155 |
| Maximum RSS in bytes | 130,867,200 | 130,695,168 |
| Retired instructions | 7,637,289,391 | 7,658,371,494 |

Instructions increased by 0.28%. Concurrent package checks and builds
make elapsed time noisy. This control measures the default path only.

## Pinned inputs

All 171 previously accepted Cubical v0.9 modules and all 103 agda2hs
modules produced identical checked lines in reference, native, cached
and projection modes. These replays do not count additional passes.

The standard library replay at cdeeb59e matched the previous reference
run byte for byte, including warnings, on all 1,187 files.

## Upstream Cubical

The [previous 652](../2026_12_13_projection_demand/README.md) all passed
again with the same grouping at cdeeb59e. These [11 additions](added.txt)
bring the [cumulative list](checked.txt) to 663 of 1,257 at f92da774.
Use the previous invocation and one import per line as before.

- At cdeeb59e check `Fin426c.agda` importing LehmerCode, SumFin.Properties
  and SumFin in that order. A larger importer stopped in Graph.Examples
  at line 77, then in FinSet.Base at line 52 after excluding the graph.
- With the [local with-clause](../../../decisions/1088_local_with_motives.md)
  and [projection](../../../decisions/1089_pruned_field_calls.md) changes
  check `Checked427.agda` with the other eight paths in added.txt order.
  All eight also passed as separate files. Agda 2.8.0 accepted both
  the 30-file finite set group and the eight-file importer.

## Focused controls

With one reference job, the 27 definitions of OperationsNat in a scratch
copy with the two local helper motives supplied explicitly produced
identical output. In five alternating pairs, median wall time went from
0.95 to 0.97 seconds, user time from 0.56 to 0.55 seconds and peak RSS
from 77,234,176 to 77,201,408 bytes.

The projection control repeated a pair-pattern eliminator 256 times
under lossy unification. All 774 definitions matched. Eight alternating
pairs gave median wall and user times of 0.03 and 0.02 seconds for both,
with peak RSS 21,028,864 to 21,020,672 bytes and retired instructions
213,778,158.5 to 213,704,579. No speedup is inferred.
