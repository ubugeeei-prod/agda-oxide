# Projected records in path endpoint comparisons

[Decision 2354](../../../decisions/2354_projected_endpoints.md) moves a
typed eta expansion ahead of comparison. The [previous measurement](../2026_12_17_transport_prefix/README.md)
counted ordinary postponements in Woset Simulation. This time we start
before the first postponement. All measurements use ordinary evaluation.

## Woset Simulation

Check `Cubical/Relation/Binary/Order/Woset/Simulation.agda` with a
560 million step module budget. In application checking, mark the
result comparison at tokens 14,578 and 14,607 in context size 10.
At the first entry both builds have 65,243 assignments, 69,640 metas,
4,322 retractions and no pending equations. Start at entry to the
result case and finish when subtyping returns. The original does not
return within budget, so also stop a run at the 2,097,152nd
[postponement](queue.csv) at this origin.

| [Interval](comparisons.csv) | End | Steps from entry | Pending at end |
| --- | --- | ---: | ---: |
| Original at 14,578 | Queue stop | 48,765,232 | 2,097,152 |
| Original at 14,578 | Budget | 49,735,170 | 2,147,112 |
| Candidate at 14,578 | Return | 43,489 | 0 |
| Candidate at 14,607 | Return | 43,531 | 0 |

The original spends over 1,121 times as many steps reaching the
queue stop as the candidate spends finishing the first comparison.
This is a lower bound for that comparison alone. The candidate
spends 155 steps at each site up to the prepared marker, including
selection of the comparison family. Each time four record assignments
introduce eight field metavariables. Conversion makes eight more
assignments. Including preparation and diagnostic markers, allocation
between entry and return is 10,841,768 and 10,863,656 bytes
respectively. The two comparisons and intervening work take
92,527 steps.

### Cost before the first comparison

Stop at assignment 65,243. All eight [runs](runs.csv) agree at the
first 18 [sampled assignments](assignments.csv) through the retraction
column. The digest starts at assignment 64,622 and includes a bounded
hash of the value. Hashes and counters help align runs. They do not
prove equality.

| Through this assignment | Original | Candidate |
| --- | ---: | ---: |
| Module steps | 510,263,815 | 510,263,905 |
| Process allocation in bytes | 168,726,693,840 | 168,727,475,888 |
| Retired instructions | 1,175,024,123,681 | 1,175,065,825,523 |
| Peak RSS in bytes | 1,126,072,320 | 1,097,056,256 |

### Same budget, different stopping points

Repeat the full budget runs after integrating [blocked pair calls](../../../decisions/2353_blocked_pair_calls.md).
Both bases give the same entry, preparation and return step counts
and the same stopping points.

| Run | Origin | Assignments | Pending | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| before560 | 14,578 | 65,243 | 2,147,112 | 2,491,334,656 |
| later560 | 14,730 | 65,296 | 1 | 1,565,736,960 |
| trunkbefore560 | 14,578 | 65,243 | 2,147,112 | 2,652,831,744 |
| trunklater560 | 14,730 | 65,296 | 1 | 1,613,529,088 |

These are single processes with diagnostic hooks, including a hash
for each ordinary postponement while still at assignment 65,243 and
origin 14,578. The pending column counts outstanding equations at the
stop. Zero at a return does not rule out earlier retries. None of the
runs checks Simulation to completion. Neither total instruction counts
nor peak memory here compare completed work.

For [two additional runs](budget.csv) omit the probes and environment
variables. Keep the 560 million step limit and start from the first
base. Both report the same resource diagnostic. Retired instructions
fall from 1,345,359,960,314 to 1,258,505,957,391 (6.46%) and peak RSS
from 2,527,674,368 to 1,784,823,808 bytes (29.39%). These figures
describe one run per build with a fixed budget. The checker reaches
different parts of the input.

### Work after assignment 65,296

The last assignment leaves 49,631,481 steps. At origin 14,730
[two shared quotations](quotations.csv) cross 131,072 visits, one of
them also crossing 262,144. To find out what surrounds these reads,
repeat trunklater560 separately with [sample.patch](sample.patch) on
top of both candidate probes. Capture up to 180 frames at the first
tick at or below each remaining fuel target, starting at 49,500,000
and decreasing by 250,000. Ignore the final exhaustion at zero.
The largest gap between a target and the observed tick is 17 steps.
This diagnostic reaches the same assignment, quotation marks and
budget stop. Its allocation and instructions are excluded from runs.csv.

Of [198 samples](samples.csv), 196 include the Rename module and 83
show its caller `Unify__Unify_metavariables.assign`. 123 include
`Eval__Eval_projection`, 98 include `Eval__Eval_limits.variable_bound.go`,
54 include `Eval__Eval_readback` and two include `Eval__Eval_quotation`.
All but one of the variable bound samples also include Rename. Each
column records the presence of at least one matching frame. Counts
overlap, deeper frames can be absent and ticks do not sample elapsed
time. These observations suggest investigating renaming under binders
and repeated variable bounds during assignment. They do not measure
the amount of redundant work.

### Trial under a full context

All 83 samples with a visible assignment also contain
`Rename.rename_full`. Here every variable retains its position.
In a [private trial](trial.patch), allow just the assignment of
meta 69,699 at level nine to reuse completed terms in the existing
[sparse read table](../../../decisions/1424_reopened_variables.md).
The search keys, limits and hit charge stay the same. The table
belongs to a single traversal.

Use [the last assignment and three quotation markers](identity.csv)
to follow the unfinished read. From assignment 65,296 to the first
131,072-visit marker the cost falls from 16,617,867 steps to
6,851,021. The next two markers retain the same 9,766,846 step lead.
These are internal checks on the path through the computation. A hash
cannot establish that two finished solutions would be equal.

At both 560 and 600 million steps the two builds still stop at
origin 14,730 with 65,296 assignments and one pending equation.
Neither trial returns from the marked call. Over 80 million steps
elapse after the third marker in the larger trial with no further
assignment. Establish what these steps build before considering a
change to the full-context solver.

Repeat the trunklater560 run with and without the trial patch, keeping
`probe.patch` and `prepared.patch` on both. Leave out the sampler. For
the 600 million step runs set `SOLVE22=65297`. Use the same command
without the process counters for these extra observations. The trial
is a workload-specific diagnostic. It is absent from the checker.

## Scaling and completed checks

[Scale the tree](scaling.csv) in `image p`, which exposes both
projections of a pair and also embeds the first in a full binary tree.
Each of 64 checks returns 13 definitions. Measure `Check.run` including
initialization, after preparing the source. All four modes have the
same step counts.

| Height | Steps before | After | Native bytes before | After |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 218 | 219 | 1,433,856 | 1,429,848 |
| 2 | 266 | 279 | 1,442,304 | 1,437,624 |
| 4 | 458 | 487 | 1,476,096 | 1,468,728 |
| 6 | 1,226 | 1,159 | 1,611,264 | 1,593,144 |
| 8 | 4,298 | 3,847 | 2,151,936 | 2,090,808 |
| 10 | 16,586 | 14,599 | 4,314,624 | 4,081,464 |
| 12 | 65,738 | 57,607 | 12,965,376 | 12,044,088 |
| 14 | 262,346 | 229,639 | 47,568,384 | 43,894,584 |

Search costs more steps through height four. At height 14 it saves
12.47% of steps and 7.72% of allocated bytes. Constructing the tree
still costs exponential work in its height. The regression test checks
the height-eight example at 3,847 steps and resource exhaustion at
3,846. Agda 2.8.0 and both builds accept the example and reject
disabling eta, omitting the second field or demanding conflicting
projections. Diagnostic details can change. For the missing field the
location moves from column 20 to 15. For conflicting projections the
candidate reports the enclosing path mismatch. In compact CLI output
for `mixed/Endpoint.agda` the latter grows from 51 to 4,135 bytes.

The dependent case uses a package whose second field has the type
specified by its first. Both builds and Agda accept separate hidden
packages at the two endpoints. All three reject reusing one package
for two arbitrary endpoints and supplying an element from an
unrelated carrier.

Run [unmodified executables](controls.csv) in three fresh processes
per build per input. All 24 checks succeed with identical standard
output per input. Use 100 million steps and the native mode.

| Input | Definitions | Median instructions before | After | Change | Median RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data/Nat/Root | 87 | 18,717,214,839 | 18,736,155,780 | +0.10% | +0.79% |
| HITs/Sn/Multiplication | 113 | 62,835,001,352 | 62,873,440,761 | +0.06% | −2.23% |
| HITs/SmashProduct/Hexagon | 33 | 87,239,257,678 | 87,335,174,745 | +0.11% | −3.11% |
| Endpoint at height 14 | 13 | 454,528,487 | 392,300,828 | −13.69% | −6.19% |

## Replay

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start with `fe725c1c`
or the indicated base for the two trunk rows. For the candidate copy
only [metas.ml](../../../../agda-oxide/semantics/elab/constraints/metas.ml)
and [head_application.ml](../../../../agda-oxide/semantics/elab/expressions/head_application.ml)
from `054fde5f`. Apply patches to separate scratch trees with
`git apply --no-index --directory="$TREE" "$HERE/probe.patch"`
using a relative tree path. No hooks ship in the implementation.

For Simulation apply [probe.patch](probe.patch), then either
[entry.patch](entry.patch) for the original or
[prepared.patch](prepared.patch) for the candidate. Set the three
environment variables from the corresponding columns in runs.csv.
Zero disables a stop. The probe caps each shared quotation at
1,048,576 visits starting at solution 65,000. No run reaches the cap.
Intentional stops and fuel exhaustion exit with status 3.

Build with `dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe`.
Use 560000000 for `STEPS` and the full Cubical-relative path including
`Cubical/` and `.agda` for `FILE`.

```sh
SOLVE22="$SOLVE" QUEUE22="$QUEUE" WATCH22="$WATCH" /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps "$STEPS" --include "$UPSTREAM" "$UPSTREAM/$FILE"
```

For controls omit all patches and probe variables. Input names in
table order are `nat`, `sn`, `hex`, and `tree`. Use the source in
[scaling.patch](scaling.patch) with height 14 as `Endpoint.agda` for
the tree, with no include directory. For scaling apply just that
patch to the original tests on each build. Build and run
`_build/default/agda-oxide/semantics/elab/metas_test.exe` with the
same release profile and collect the `scale22` lines. All allocation
measurements use `Gc.allocated_bytes`.
