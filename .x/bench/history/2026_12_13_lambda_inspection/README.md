# Comparing lambda arguments in one inspection

The [decision](../../../decisions/1057_lambda_inspection.md) covers the
semantic and resource guards. Use the pinned OxCaml 5.4.0+ox on Darwin
arm64, release builds and one worker in reference mode unless stated.
MB and GB are decimal. Keep the completed controls separate from
experiments interrupted by a step limit.

## Which arguments cost the most?

Following [the transport profile](../2026_12_13_interval_products/README.md),
instrument two projected functions at origin 11452 in Cubical's
Woset.Simulation. The [argument trace](arguments.csv) includes the
initial inspection and any replay. Number arguments from one in source
order. Exclude nested comparisons of either selected head from the
exclusive column. Other heads are still included. Stop after 100 million
steps. Repeating the same hash of an argument does not establish that
it is interchangeable with an earlier argument.

| Projected function | Entered | Returned true | Interrupted | Expensive argument | Exclusive steps on that argument |
| --- | ---: | ---: | ---: | --- | ---: |
| Foundations.Equiv.equivImplicitΠCod-fst | 114 | 111 | 3 | 7, the family of equivalences | 37,404,561 |
| Foundations.Equiv.isom-fun | 134 | 132 | 2 | 9, the domain equivalence | 28,824,598 |

Some of the second function's ninth arguments were pairs consisting
of a lambda and a stuck compEquiv-snd. The first function's seventh
arguments could have different lambda code on the two sides and very
different capture lists. All completed selected calls succeeded. Other
comparisons below these calls can still fail locally and select eta.

A [separate counter](queries.patch) at the same limit recorded 22,120
inspection queries at the old Glue mode selection, nine at the erased
head, and 35 and nine at flexible heads on the left and right. Counting
mode queries includes failed paths. Suppressing a query on rigid Glue
operands alone left the first read requesting replay. The erased inputs
observed on this path had two empty spines. Three successive reads cost
19,116,360, 19,111,107 and 19,110,533 steps. Moving both questions
behind their shape checks avoids these repeated walks.

## Compare the same retry

The seventh call of equate_retried at this origin is the first long one.
It runs at level 9 with 69,286 metas and 64,845 solutions. An observer
recorded its position in the work queue, return and remaining budget.
Each version returned with the same solution count and no new pending
equations. Then use [fresh processes](cuts.csv) without the retry
observer, stopping at the two corresponding step counts. In all six
runs the interruption is at depth zero with the same origin, number of
solutions and 5,845 globals. Subtract the two cumulative allocations
for each executable, including any costs of setting up the table.

| Version | Begin at | End at | Steps | Allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| start | 24,633,230 | 238,098,849 | 213,465,619 | 51,998,851,096 |
| lambdas | 24,614,414 | 43,731,733 | 19,117,319 | 4,960,432,464 |
| retained | 24,614,414 | 28,089,924 | 3,475,510 | 911,855,728 |

This is a 61.4-fold reduction in steps and a 57.0-fold reduction in
allocation on this equation. The heap live after a full major collection
was about 91.24 MB on both sides of each cut. Process CPU times at these
cuts are single observations and include startup and collection.

[Milestones](milestones.csv) include completed retries over one million
steps. The ordinal counts every entry at the origin, including trivial
calls. Each row gives the level, solved count, number of metas and length
of the new pending list on return. These diagnostic builds include the
cost of printing events. Use their step counts to compare strategies.
Some timings overlap other builds.

| Trial | Steps on retry 7 | Steps on retry 12 |
| --- | ---: | ---: |
| start_progress, original | 213,465,619 | interrupted before entry |
| both_progress, two shape tests | 19,117,319 | 19,071,237 |
| memo_progress, physical pairs of values | 19,117,319 | 19,071,237 |
| clos, captured values with 128 buckets and eight ways | 3,289,901 | 19,071,237 |
| small, 16 buckets and two ways with a 32,768 step minimum | 4,139,985 | 19,071,237 |
| pair, 64 buckets and two ways | 3,495,898 | 19,071,237 |
| counts, 32 buckets and four ways | 3,443,074 | 19,071,237 |
| syntax1, also compare copied bodies with a bounded syntax walk | 3,448,285 | 18,018,879 |
| guarded, smaller capture budget and delayed probes after misses | 3,476,076 | 19,071,237 |
| last_stats, retained with later activation | 3,475,510 | 19,071,237 |

The physical table used 256 buckets and four ways, admitting pairs
costing 256 steps. Even after 2,168 lambda insertions in retry 12 of
the counts trial, none of the 14,681 candidates with matching level
and binders shared the left body object. Retry 7 had 120 hits. The
retained version limits the number of reachable pairs and keeps the
syntax fallback out of the unifier's ordinary lambda case.

## Completed controls

Use [seven paired rounds](paired.csv) after one warmup round, alternating
execution order. Start a fresh process for every input. Require the
expected path and definition count. For each round sum the six wall
times before taking the median. Both variants include the CLI meter
and the same interruption observer. Concurrent work on the host and
startup affect the timings.

| Root | Before ms | After ms | Before steps | After steps |
| --- | ---: | ---: | ---: | ---: |
| Cubes | 370.936 | 357.929 | 1,609,155 | 1,289,821 |
| Cubes.Subtypes | 188.811 | 170.081 | 1,135,328 | 816,234 |
| Slice.Base | 366.209 | 365.940 | 2,125,423 | 2,125,423 |
| Isomorphism | 180.516 | 179.479 | 1,013,101 | 1,013,101 |
| HLevels | 133.049 | 135.103 | 482,851 | 482,851 |
| Nat.Properties | 238.862 | 234.009 | 444,187 | 444,187 |
| Six roots | 1479.410 | 1445.337 | 6,810,045 | 6,171,617 |

Wall time fell by 2.3%, steps by 9.4% and cumulative allocation by 4.6%
from 3,789,462,064 to 3,614,018,880 bytes. The two Cubes roots import
common code. These are independent invocations. HLevels was 1.5% slower.
The whole step reduction on this set already comes from
[the replay guards](controls.csv). The additional lambda table and
capture checks cost 544,592 bytes across the six roots relative to
that version. [An earlier activation trial](tune.csv) also spent extra
bytes without saving steps on this set. The table targets larger
comparisons. [One round in each evaluation mode](modes.csv) confirmed
the same step totals and definition counts in all four modes.

The integrated development build at ad2a92f6 checked [60 selected
upstream roots](checked.csv) with three workers in reference mode.
The first 47 matched the paths and definition counts of the [previous
selection](../2026_12_13_interval_products/checked.csv). The next 11
are additions between the inventories of
[499](../2026_12_13_dunce_cap/checked.txt) and
[510](../2026_12_13_suspension/checked.txt). Those 58 matched an
earlier run with both changes before the two-sphere merge.
The last two cover HITs.S2 after [deferred path transport](../2026_12_13_path_demand/README.md).
All 60 returned their expected paths in order. This is a subset check.

## Remaining work in Woset.Simulation

All [interrupted checks](retries.csv) returned status 3. At 400 million
steps the number of calls to equate_retried returning normally at the
selected origin went from nine to 41. Both reached 64,847 solutions and
5,845 globals. Returning normally can enqueue more comparisons. It does
not certify a solution or acceptance of the declaration.

At 100 million steps the retained version has 640.08 MB live at
interruption. At 400 million the corresponding value is 406.39 MB.
An integrated development build at f7c936e8 also exhausted the ordinary
100 million steps with maximum RSS 809,992,192 bytes according to
Darwin `/usr/bin/time -lp`. These observations are at different
operations and do not establish a peak reduction.

The one billion step diagnostic returned from 67 retries before stopping
inside retry 68. It still had 64,847 solutions. Retry 44 alone cost
242,687,361 steps and increased the new pending list from one equation
to ten. Retry 46 cost 198,718,684 more steps. By then there were twelve
new equations. The last sampled interruption was in restrict_face_lambda
during a Glue comparison. That stack alone says little about retention.

The [liveness experiment](liveness.patch) only runs after step exhaustion.
First measure after a major collection at the interruption. Then unwind
the failed comparison, which clears its local inspection and record
opening state. Finally disconnect the pending list in the disposable,
already failed process, collect again and propagate the same resource
exception. This last intervention is strictly diagnostic. Discarding
obligations in the checker would be unsound.

| One billion steps | Live bytes after collection |
| --- | ---: |
| At interruption | 6,015,842,768 |
| After unwinding the comparison | 5,038,311,680 |
| After disconnecting the pending list | 403,174,680 |

The list kept about 4.64 GB reachable in this experiment. The change
on unwind also includes the active call stack and other local state.
Neither difference measures the size of the new table alone.

A [second cut](retention.csv) uses 844,178,910 steps, the end of
retry 46. It stops at depth zero. [Queue order](queue.csv) is newest
first. In this diagnostic only, unlink groups of equations after the
failure and measure after a full major collection at each boundary.

| New pending equations kept | Live bytes |
| --- | ---: |
| All 12 | 5,038,311,664 |
| Oldest 10 | 5,038,311,504 |
| Oldest one | 403,174,744 |
| None | 403,174,664 |

Removing the nine entries added during retry 44 made 4,635,136,760
bytes collectible in this order. Every one of these entries compares
an application of PathP.apply blocked on meta 69261 with another
application of that primitive. They span levels 16 through 20 and
spines of six or seven eliminations. This is collective retention.
The data do not partition the bytes among the nine entries. The other
three entries involve meta 69147. Meta numbers are local to this
diagnostic build and input. The next experiment should identify
the captures shared by the nine path applications and the information
each must preserve to retry after a solution. Neither the blocker nor
the common head implies interchangeable equations.

## Replay

Use three disposable checkouts at `8c6cb8d6` to isolate these changes
from concurrent Cubical development. Set `METER` and `OBSERVER` to
the absolute paths of the [CLI meter](../2026_12_13_common_evaluation/measure.patch)
and [heap observer](../2026_12_13_woset_assignment/observe.patch).
Set `UPSTREAM` to Cubical at
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Use the pinned toolchain and
the workspace fixtures.

```sh
# Use neither diff for start, the first for lambdas, both for retained.
git diff 41063155 4c46eb65 -- agda-oxide/semantics/core/unify.ml | git apply -
git diff 817ed98c f7c936e8 -- agda-oxide/semantics/core/unify.ml | git apply -
git apply --include='agda-oxide/bin/*' --include=measure.ml "$METER"
git apply --include=agda-oxide/semantics/core/term.ml "$OBSERVER"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
```

Copy each resulting `_build/default/agda-oxide/bin/agx.exe` to its
variant name in a common directory. From the workspace run the meter
with those executable paths.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat /path/start /path/retained
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat /path/start /path/retained
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 "$AGX" check --jobs 1 --eval-mode reference --max-steps "$LIMIT" --include "$UPSTREAM" "$FILE"
```

For Woset set `AGX` to the chosen executable and `LIMIT` to the matching
row of cuts.csv. Build each observer independently on top of the meter
and heap observer. Use [trace.patch](trace.patch) or [queries.patch](queries.patch)
only with start. Use [progress.patch](progress.patch) for the retry rows.
Its output contains `eq begin`, `eq ok` and `read` lines. The first two
give the entry fuel, elapsed steps, solutions, meta extent, level,
pending count, cumulative bytes and CPU seconds. The third lists
inspections of at least 65,536 steps and whether they request replay.
Use [liveness.patch](liveness.patch) or [queue.patch](queue.patch) only
with retained, without the progress observer. The diagnostic patches
use process I/O and belong exclusively in disposable builds.
