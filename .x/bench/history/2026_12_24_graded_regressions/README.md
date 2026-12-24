# Restore two recorded modules of graded-type-theory

Decisions [3859](../../../decisions/3859_longer_pruning_search.md) and
[3860](../../../decisions/3860_copied_instance_types.md). The base is
`932434ffe`. Release builds on 32-vCPU testboxes, one job per process and the
default step budget.

| Module under `Graded/Modality` | First failing commit | Base | Now |
| --- | --- | --- | ---: |
| `Instances/Erasure/Combined/Equivalent` | `06d9737ad` | 1664:9, ambiguous constructor | 25 s, 2.1 GiB |
| `Extended/K-not-allowed/No-erased-matches` | `40b2129d0` | 648:18, step budget | 27 s, 2.0 GiB |

## Searches of a copied instance

A record module with one instance is applied to a named record whose field takes
4,000 steps. The steps to check the file grow with the number of searches:

| Searches | Base | Now |
| ---: | ---: | ---: |
| 1 | 4,339 | 2,277 |
| 4 | 16,975 | 2,586 |
| 8 | 33,855 | 3,016 |
| 16 | 67,520 | 3,910 |

A search for an instance that does not exist is still rejected with the same
message.

## Names are still useful

Ordinary members keep the names of their arguments. These files apply a module
to a record with an expensive field, without instances. The last column unfolds
every member within 65,536 steps, which also accepts `No-erased-matches`:

| File | Base | Now | All members unfolded |
| --- | ---: | ---: | ---: |
| Members that do not compute the field | 542 | 542 | 10,586 |
| Sixteen uses of a small member | 2,467 | 2,467 | 35,381 |
| Field with a tree of height 26 | 542 | 542 | 131,607 |

## Regressions

- The 1,908 recorded modules of TypeTopology, graded-type-theory, equality,
  logrel-MLTT and mech-type-theories are 228 modules and their imports. 227 of
  the 228 pass. TypeTopology `Iterative/index` stops at `Iterative/Ordinals`
  1139:21 on the base as well.
- All 502 agda-categories modules were checked again. 501 pass, and
  `Diagram/End/Fubini` stops at 94:16 as before.
- 211 files from all projects have equal output. One file exceeded the 100-second
  limit of that run on a loaded testbox. Four runs side by side took 168 and
  169 s with the base and 169 s twice with the change.
- Instructions over 28 of the files changed by at most 0.02%.

## Counts

Both modules count again: the 47 additional projects reach 6,578 of 6,760
modules (97.31%), and all pinned projects 8,551 of 12,343 (69.28%).
