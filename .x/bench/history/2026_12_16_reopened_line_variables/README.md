# Reopened variables in a lossy transport line

[Decision 2217](../../../decisions/2217_reopened_line_variables.md)
compares A `06bdeb2e61206e468c582f80b1cffe95e205dbb6` and
B `2d7ba035a7c2aeda1167d43ea1c9a9c4b7fff088`. The intermediate
commit `84ee3765` adds an experimental patch to the benchmark archive.
Neither binary includes that experiment.

## Reproduction

Use the [same commands, fixture and prefix](../2026_12_16_lossy_image_quotation/README.md)
with the default limits and pinned OxCaml 5.4.0+ox on an Apple M2 Max
running macOS 26.6.2. Use separate processes with a single job each.
The completed inputs are `gp158.agda` and the original
`Cubical/Data/IterativeSets/Sigma.agda` at Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Agda 2.8.0 accepts
the prefix. All reference runs report identical output per input.
B also accepts its 114 definitions in cached, projection and native
modes. Sigma has 22 definitions.

## Measurements

The first block overlaps a build of the new tests. The reverse order
block ran after those tests completed. Other activity on the shared
host varied throughout.

| File | Version | Wall s | User s | Max RSS bytes | Retired instructions | Cycles |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| gp158 | A | 13.31 | 13.17 | 386973696 | 133326509147 | 31846500636 |
| gp158 | B | 14.90 | 13.92 | 388349952 | 129820899618 | 32359301294 |
| gp158 | B | 14.27 | 13.93 | 388251648 | 129796616727 | 32080380111 |
| gp158 | A | 13.16 | 12.96 | 386662400 | 133344587092 | 31439238904 |
| gp158 | B | 14.03 | 13.76 | 388284416 | 129790056409 | 31757333613 |
| gp158 | A | 13.47 | 13.28 | 387891200 | 133329950811 | 31851642007 |
| gp158 | A | 13.16 | 12.99 | 386662400 | 133334033397 | 31499833168 |
| gp158 | B | 12.74 | 12.50 | 388612096 | 129808047736 | 30483624764 |
| Sigma | A | 1.41 | 1.35 | 158777344 | 13482990041 | 3389921761 |
| Sigma | B | 1.39 | 1.35 | 158613504 | 13455367143 | 3334636070 |
| Sigma | B | 1.42 | 1.37 | 158695424 | 13457753512 | 3399496223 |
| Sigma | A | 1.41 | 1.38 | 158924800 | 13452047740 | 3375178036 |

GroupPath through line 158 retired 2.645% fewer instructions in ABBA
and 2.650% fewer in BAAB. Maximum resident bytes increased by 0.383%
and 0.302%. The first block increased user time by 6.582%, elapsed
time by 10.200% and cycles by 1.823%. The second block reduced user
time by 0.038% and cycles by 1.753% with 0.526% higher elapsed time.
These runs establish a repeatable reduction in executed instructions.
Elapsed time did not improve. Sigma showed little change with 0.081%
fewer instructions and 0.124% lower maximum resident bytes.

## Remaining limit

On the original `Cubical/Algebra/Group/GroupPath.agda`, both builds
exited 3 with the same step limit diagnostic. Each build reached a
different amount of work before exhaustion. This excludes the input
from timing comparisons and from new coverage.

In a separate diagnostic trial, applying the rebuilt-variable guard
to all recent reads left 11,280,852 steps at the first expensive
argument at origin 2648, up from 11,046,803. Restrict the change to
lossy line reading because the stack sample identified that particular
caller. A separate 64-step exact spine probe under lossy inference
left only 11,020,507 steps and was discarded.
