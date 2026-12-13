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
