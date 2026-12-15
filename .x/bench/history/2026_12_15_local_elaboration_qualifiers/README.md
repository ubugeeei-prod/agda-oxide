# Local elaboration qualifiers

Compare `7ca405bf9` with the same source plus the six-file alias change
using the pinned Darwin arm64 OxCaml build. Before timing, warm each build
and compare exact output. The PS-Lenses `FilterExample.agda` check at
`c528a6b8` with standard library `2a5a0dec` reports 457 definitions in each
build. The ten reflection examples report 84 definitions in total. All
34 reflection examples have identical outcomes and diagnostics in each of
the four evaluators.

For each workload run `/usr/bin/time -lp ag2o check --jobs 1
--diagnostics compact --eval-mode reference` in the order below. FilterExample
uses the PS-Lenses root and the standard library `src` as include directories.
Reflection uses `.x/fixtures/owned/features` as an include directory and the
`ch49_reflection` examples numbered 05, 08, 10, 11, 12, 15, 16, 23, 24, and 34.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| FilterExample | Before | 1.95 | 1.69 | 207798272 | 11897828663 |
| FilterExample | After | 1.69 | 1.56 | 208158720 | 11901113716 |
| FilterExample | After | 1.86 | 1.58 | 208076800 | 11904354677 |
| FilterExample | Before | 1.92 | 1.69 | 208781312 | 11907787075 |
| FilterExample | Before | 1.92 | 1.71 | 207929344 | 11893963903 |
| FilterExample | After | 1.97 | 1.72 | 207847424 | 11906729653 |
| Reflection | Before | 0.09 | 0.07 | 24264704 | 667548219 |
| Reflection | After | 0.13 | 0.07 | 24510464 | 667563671 |
| Reflection | After | 0.10 | 0.07 | 24412160 | 666738477 |
| Reflection | Before | 0.10 | 0.07 | 24559616 | 665702605 |
| Reflection | Before | 0.12 | 0.08 | 24428544 | 663593472 |
| Reflection | After | 0.10 | 0.07 | 24510464 | 663859220 |

Median instructions increased 0.05% on FilterExample and 0.16% on
reflection. Median peak RSS increased 144 KiB and 80 KiB respectively.
The samples were collected on a host with concurrent project activity.
