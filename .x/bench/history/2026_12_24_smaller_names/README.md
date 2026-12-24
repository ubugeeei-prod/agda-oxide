# Keep only names that are no larger than their image

[Decision 3858](../../../decisions/3858_smaller_names.md). The base is
`1386055b2`. Release builds on 32-vCPU testboxes.

A run of all 502 agda-categories modules with this change accepts
[**501**](categories.txt) (99.80%), each in its own process with the default
budget. `Bicategory/Construction/Spans/Properties` is back.
`Diagram/End/Fubini` remains and has never passed.

`SyntheticHomotopyTheory/Circle/Induction` of TypeTopology is back as well. It
and eight recorded modules that import it had failed since `17cefacfb`.

**Recorded modules of five projects.** TypeTopology, graded-type-theory,
equality, logrel-MLTT and mech-type-theories have 1,908 recorded modules. They
are 228 modules and their imports. 225 of the 228 pass. The other three also fail
on the base, so this change lost nothing:

| Module | Stops at |
| --- | --- |
| TypeTopology `Iterative/index` | `Iterative/Ordinals` 1139:21, step budget |
| graded-type-theory `Graded/Modality/Extended/K-not-allowed/No-erased-matches` | 646:10, step budget (base: 648:18) |
| graded-type-theory `Graded/Modality/Instances/Erasure/Combined/Equivalent` | 1664:9, ambiguous constructor |

**Work.** Two samples of 211 files from all projects had equal output on every
file that finished under both builds. Instructions over 28 of the files changed by
-1.64% in total (geometric mean -1.1%). Single files moved between -12.8%
(`Equivalents`) and +0.41% (`Complete`). CPU times of single files vary by up to
a factor of two on a loaded testbox and are not reported.

## Counts

TypeTopology goes from [1,001](../2026_12_24_costly_member_types/README.md#typetopology)
to 1,010 of 1,035: the nine modules that stopped at `Circle/Induction` pass and
the four that stop at `Iterative/Ordinals` do not.

The two graded-type-theory modules in the table had been counted since 15 and 21
December and now fail. Leaving them out, the 47 additional projects reach 6,576
of 6,760 modules, and all pinned projects 8,549 of 12,343.
