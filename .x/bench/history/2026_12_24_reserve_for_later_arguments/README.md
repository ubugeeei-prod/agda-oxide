# Keep the scan reserve for the arguments after an interrupted one

[Decision 3861](../../../decisions/3861_reserve_for_later_arguments.md) brings
back `Iterative/Ordinals` of TypeTopology and the three recorded modules that
import it. They had failed since `9cdcb532a`.

| Module | Before | After |
| --- | --- | --- |
| `Iterative/Ordinals` | out of steps at 1139:21 after 114 s of CPU | passes in 6 s |
| `Ordinals/CumulativeHierarchy-Addendum` | passes | passes in 7 s |

## Recheck of the recorded modules

Every recorded module of these projects was checked in its own process with the
default budget. No module is lost to this change.

| Project | Recorded | Accepted |
| --- | ---: | ---: |
| [TypeTopology](type_topology.txt) | 1,014 | 1,014 |
| agda-unimath | 3,039 | 3,039 |
| graded-type-theory | 440 | 437 |
| equality, logrel-MLTT and mech-type-theories | 454 | 454 |
| The 36 smaller projects | 996 | 996 |
| agda-categories | 500 | 500 |

The three graded-type-theory modules fail without this change as well.
[Decisions 3859 and 3860](../2026_12_24_graded_regressions/README.md) have since
restored them: `Extended/K-not-allowed/No-erased-matches`,
`Instances/Erasure/Combined/Equivalent` and its importer `Combined/Erased`.

With both changes the 47 additional projects reach 6,582 of 6,760 modules again,
and all pinned projects 8,555 of 12,343. Cubical Mini and Cubical Categorical Logic
were not rechecked, so these two totals remain cumulative.

## Method

The checks ran on 32-vCPU testboxes. The first pass used
`bench.exe corpus --jobs 28`, which stops a module after 30 s. It ran on
`1386055b2` with this change. Every recorded module that it did not accept ran
again with a limit of 1,500 s, on `932434ffe` with this change or, for part of
agda-unimath, on the first build. The two agda-unimath modules that
`1386055b2` rejects, `synthetic-homotopy-theory` and
`identity-systems-descent-data-pushouts`, pass on `932434ffe`.

Cedille, HoTT-Agda, IAL, x86-agda and Schmitty need `--no-libraries`. The module
`functorlogic.ModesMulti` of Licata HoTT needs `--rewriting` and `metatheory` as its
root.
