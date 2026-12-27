# Local types that are too large to evaluate

Release builds, one job per process and the default step budget of 100 million. The
base is `6cacba03c`.

`DomainTheory/Examples/Ordinals` of TypeTopology and three modules that import it now
check, because the checker
[keeps the names in a type that is too large to evaluate](../../../decisions/3876_names_in_large_local_types.md).

| Module | Base | Now | Time | Peak memory |
| --- | --- | --- | ---: | ---: |
| `DomainTheory/Examples/Ordinals` | exhausted at 130:10 | checks | 8.5 s | 1.8 GB |
| `DomainTheory/Part-II` | exhausted in an import | checks | 13.1 s | 1.6 GB |
| `DomainTheory/Continuous-and-algebraic-domains` | exhausted in an import | checks | 13.8 s | 2.0 GB |
| `DomainTheory/index` | exhausted in an import | checks | 20.4 s | 2.4 GB |

`Ordinals` passes with `--max-steps` at 20 million and not at 10 million. Before the
change it used up to 73 GB.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes, all on the final
build. No recorded module is lost.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_27_unread_normal_forms/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,056 within 480 s, and 17 more with five jobs and a limit of 1,500 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

`literature` of agda-unimath ran out of memory next to 25 other checks and passes with
five jobs.

## Counts

[Four modules](additions.txt) bring the [cumulative count](current.txt) of the 47
additional projects to **6,655 of 6,739** (98.75%), or 70.62% of all 9,424 files. The
[52 pinned projects](projects.tsv) reach 8,628 of 12,343 (69.90%).
TypeTopology reaches 1,027 of 1,035.
