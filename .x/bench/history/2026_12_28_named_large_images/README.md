# Names for calls with large images

Release builds, one job per process and the default step budget of 100 million. The
base is `1f25701ef`.

`UF/Classifiers-Old` of TypeTopology solves metavariables with calls whose values have more
than 100 million nodes when written out. The checker now
[keeps the name of such a call](../../../decisions/3878_named_large_images.md).
`UF/index` imports the module and checks as well.

| Module | Base | Now |
| --- | --- | --- |
| `UF/Classifiers-Old` | exhausted at 346:54 after 91.7 s, 36.3 GB | checks in 34.9 s, 15.2 GB |
| `UF/index` | exhausted in the same place after 89.9 s, 31.1 GB | checks in 30.8 s, 10.7 GB |
| `DedekindReals/index` | checks in 14.1 s, 1.29 GB | checks in 13.8 s, 1.21 GB |
| `MetricSpaces/DedekindReals` | checks in 6.1 s, 0.94 GB | checks in 6.0 s, 0.94 GB |

Each time is a single run. With `--max-steps`, `UF/Classifiers-Old` passes at 50 million
steps and `UF/index` at 60 million, the smallest limits tried. The memory is still high:
the module holds several large values at once.

Instance search no longer visits every older metavariable at each question. After 6,400
solved metavariables the first question costs 100 steps and each later one none.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes, all on the final
build. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_27_large_local_types/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,060 within 480 s, and 13 more with five jobs and a limit of 1,500 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

`index` of TypeTopology still runs out of steps in `MetricSpaces/DedekindReals` at 877:12,
although that module passes alone.

## Counts

[Two modules](additions.txt) bring the [cumulative count](current.txt) of the 47
additional projects to **6,659 of 6,739** (98.81%), or 70.66% of all 9,424 files. The
[52 pinned projects](projects.tsv) reach 8,632 of 12,343 (69.93%).
TypeTopology reaches 1,031 of 1,035.
