# Rigid support traversal experiment

Release A used `0a22790ea`. B added a table to `rigid_outside` for one
traversal, after 4,096 steps and outside operand capture and rewriting.
The table had 512 buckets of eight entries. The hash examined up to 32
nodes. A hit required the same value object and binder depth. Only
completed negative searches costing at least 16 further steps entered
the table. The [decision](../../../decisions/3775_rigid_support_trial.md)
discards this change.

## Shared inputs

In a single reference session, apply rigid variable 0 to two copies of
the same previous node at each layer. The leaf is a fresh unsolved meta
applied to variable 1. At level 3 with only variable 0 allowed, all
searches returned false. The table reports the change in remaining fuel.

| Layers | A | B |
| ---: | ---: | ---: |
| 8 | 766 | 766 |
| 12 | 12,286 | 4,204 |
| 14 | 49,150 | 4,222 |
| 16 | 196,606 | 4,222 |
| 18 | 786,430 | 4,258 |
| 20 | 3,145,726 | 4,276 |

## Package controls

The [alternating runs](controls.tsv) checked Abstract Binding Trees'
`src/Substitution.agda` and Equality's `src/Function-universe.agda`
with the manifest include paths, one job, compact diagnostics and the
reference evaluator. All 16 outputs per input were identical. The
following means are user CPU seconds. Other jobs shared the machine.

| Input | Series | A | B |
| --- | ---: | ---: | ---: |
| Substitution | 1 | 1.6375 | 1.6500 |
| Substitution | 2 | 1.4225 | 1.5350 |
| Function-universe | 1 | 3.0600 | 3.0450 |
| Function-universe | 2 | 3.0800 | 3.1275 |

Two separate development builds tried retaining calls through a sparse
solution to reach the later pruning problem in `pisano-periods.lagda.md`.
Both exhausted the budget at 190:11. The first took 46.12 user seconds
and peaked at 812,269,568 bytes. The second, with the table and a narrower
pending-call condition, took 70.09 seconds and peaked at 845,414,400 bytes.
Those runs cannot isolate the cost of the table. Neither counts as
coverage.
