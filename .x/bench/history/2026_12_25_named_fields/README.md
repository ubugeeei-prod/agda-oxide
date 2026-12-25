# Real numbers of TypeTopology by name

Release builds, one job per process and the default step budget of 100 million. The
base is `c0538069d`.

Four modules of TypeTopology now check. Each change applies to lossy inference only.

- [Name the fields of a finished call](../../../decisions/2276_stuck_projections.md#name-the-fields-of-a-finished-call)
  instead of copying a large image into them.
- [Compare the arguments of a known record's field](../../../decisions/2276_stuck_projections.md#compare-the-arguments-of-a-known-records-field)
  when one of them is still unknown.
- [Settle pending instances](../../../decisions/3767_abbreviated_type_instances.md#endpoints-of-an-equality-datatype)
  before two equations with the same endpoints are opened.

| Module | Base | Now |
| --- | --- | --- |
| `MetricSpaces/DedekindReals` | exhausted at 877:12 | checks in 18 s |
| `DedekindReals/Extension` | exhausted in its import | checks in 29 s |
| `DedekindReals/Functions` | exhausted in its import | checks in 31 s |
| `MetricSpaces/index` | exhausted in its import | checks in 54 s |

Without the last change `Extension` stopped at 789:7, also with one billion steps. The
times are single runs on a machine that ran other checks.

The margin of `Extension` is small. It exhausts 90 million steps, and also the default
budget when `DedekindReals/index` imports it after other modules, at 702:30. That index
is not counted.

`Categories/Diagram/End/Fubini` in agda-categories still runs out of steps, now at 98:16
instead of 94:16.

## Regressions

Every module was checked in its own process on 32-vCPU testboxes.

No recorded module is lost. The files that use lossy inference, with everything that
shares their include paths, were checked on the final build. The other 4,744 files ran on
a build that differs from it only in lossy inference.

| Modules | Result |
| --- | --- |
| Recorded modules of the additional projects, except the two Cubical ones | all pass |
| Cubical Mini and Cubical Categorical Logic | the same 545 of 546 and 91 of 93 as [before](../2026_12_25_pisano_periods/README.md#regressions) |
| Upstream Cubical `f92da774`, 1,257 files | the same 1,073 pass: 1,068 within 480 s, and 5 more with fewer jobs and a limit of 1,200 s |
| Agda standard library, agda2hs | 1,187 of 1,187 and 103 of 103 |
| agda-categories | the same 501 of 502 |

Two literature modules of agda-unimath ran out of memory next to 23 other checks and
pass alone.

## Counts

[Four modules](additions.txt) bring the [cumulative count](current.txt) of the 47
additional projects to **6,639 of 6,739** (98.52%), or 70.45% of all 9,424 files.
TypeTopology reaches 1,018 of 1,035. The [52 pinned projects](projects.tsv) reach 8,612
of 12,343 (69.77%).
