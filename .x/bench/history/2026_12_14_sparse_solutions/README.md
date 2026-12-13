# Constructing a solution from part of the context

Use the [blocked call experiment](../2026_12_14_blocked_reads/README.md)
as the starting point. The [implementation](../../../decisions/1186_sparse_solutions.md)
combines two changes to the common evaluator. The workloads, pinned
compiler, upstream source and observations are the same. Steps include
budget charges and exclude uncharged work.

## Isolate the two costs

With the guard alone, a retry at level 10 starts after 303,296,713
steps. It has 32 pending equations, 64,844 solutions and 69,283 metas.
One new solution disables the enclosing bound table. While constructing
the next solution (meta 69256), the sparse renamer repeatedly traverses
a value graph from a context of ten into eight parameters.

The [visit observer](visits.patch) counts entries starting from zero.
At entry 52,428,800 the current widths are 23 and 25 in both runs.
Subtracting the fuel at that entry from the fuel at entry zero gives
279,835,128 steps with the guard and 75,470,401 with fresh bounds.
The two runs reach at least 57,409,536 and 206,569,472 entries respectively
under the same 650M budget. Neither finishes the assignment. Additional
work at a fixed limit can increase total allocation.

| Level-10 retry at the same queue state | Steps used | Allocated bytes | Solutions on exit |
| --- | ---: | ---: | ---: |
| Guard, interrupted | 346,703,287 | 47,393,502,488 | 64,845 in flight |
| Shared syntax alone, pilot | 9,523,434 | 852,111,352 | 64,846 |
| Shared syntax and fresh bounds | 2,521,021 | 834,033,784 | 64,846 |

The pilot also had the visit observer. The combined build has only the
[retry observer](../2026_12_14_blocked_reads/retry.patch). Both return
with 32 pending equations. The combined version also reduces earlier
work. It enters this retry after 263,101,799 steps and finishes it at
265,622,820. The complete source still returns resource status 3 at
650M. The number at an interrupted retry is a lower bound on its cost.

## Completed controls

In [seven alternating pairs](pairs.csv), the median of the six-root
totals went from 1.358201 to 1.328235 seconds (−2.21%) and 1.348714
to 1.319050 CPU seconds. Allocation went from 3,773,447,096 to
3,710,709,848 bytes. All 43,585 saved steps were in Slice.Base.
Its wall median went from 0.341098 to 0.309897 seconds, with 64,934,416
fewer allocated bytes. The other four Cubical controls allocated
0.51–0.58 MB more apiece. HLevels rose from 0.123530 to 0.126046
seconds. These are observations on a shared host. The [four modes](modes.csv)
checked the same outputs and counts. Each mode saved the same steps.

## Replay

Use the disposable metered trees and commands from the starting
experiment. Both trees include the runtime diff from `b9e1d4dc`.
Apply the runtime changes of the commit adding this directory to
the second tree. Name the binaries direct.exe and sparse.exe and pass
them in that order to the meter. For the combined trace add the
same retry patch and leave `CUT` unset.

For the diagnostic on the guard build add visits.patch. For bounds
alone also apply the changes to term.ml and eval.ml, then wrap the
original sparse call in `Eval.with_transport_bounds` under the same
Cubical, capture and rewrite guard. For syntax alone keep the combined
implementation but bypass `Eval.with_transport_bounds` and use a
410M budget. The pilot passed the recent table explicitly through
the recursion. The integrated version carries it in the sparse inverse.
Observer code and the meta and source filters stay in disposable builds.
