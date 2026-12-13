# What the pending path equations retain

[Decision 1169](../../../decisions/1169_pending_paths.md) explains the
bounds and the conditions for retry. The workload is upstream
`Cubical.Relation.Binary.Order.Woset.Simulation`. All Woset runs below
are partial checks. Each returned a resource error. None established
success or a semantic mismatch.

## Compare the same retry

The [previous queue experiment](../2026_12_13_lambda_inspection/README.md)
found nine pending equations keeping a large part of the heap live.
To isolate the face substitution change, start with path composition,
suspended function fields and the local blocker test enabled in all
three builds. Use the [queue observer](queue.patch) in a disposable executable.
Stop on the first return at origin 11452 with ten equations. The oldest
one was already there. All three have 64,844 solved cells and 69,283
allocated metas at this boundary.

| Metric | Fields | Restricted | Final |
| --- | ---: | ---: | ---: |
| Steps from check entry to queue | 756,685,269 | 212,323,002 | 213,676,679 |
| Steps in the retry adding nine equations | 225,360,724 | 8,923,264 | 8,888,774 |
| Cumulative bytes allocated | 182,190,746,408 | 51,593,246,208 | 51,904,152,928 |
| Live bytes after full collection | 10,850,095,648 | 407,327,000 | 413,969,776 |
| Reserved heap at that collection | 20,777,400,920 | 1,687,845,464 | 1,687,845,464 |
| Live bytes keeping the oldest equation | 6,265,686,624 | 407,299,168 | 413,941,944 |
| Difference after unlinking the nine | 4,584,409,024 | 27,832 | 27,832 |

The observer discards nine links only in the process that is about to
abort. It does a second full collection with the same stack and remaining
roots. The difference estimates their collective retention in that order,
including any sharing with other live values. It cannot assign a size
to each equation. In particular, the 10.44 GB change in total live heap
also includes less materialization outside this group. The whole-heap
measurements include other checker state and exclude non-OCaml memory.

[Queue order](queue.csv) is oldest first. The first equation waits on
meta 69144 and stays eligible for ordinary inspection. The other nine
wait on meta 69258. Five have a trailing projection. The other four are
points whose path argument is a flex with a projected rigid argument.
Their contexts span levels 16–20. The retry guard matches exactly the
nine in this group. The guard avoids conversion, and the ordered scan still visits each entry.

Across both operands of the nine equations, count distinct physical
values per argument position of `PathP.apply`. Ignore a trailing
projection for these counts only.

| Position in source order | Fields | Final |
| --- | ---: | ---: |
| Level | 7 | 4 |
| Family | 18 | 18 |
| Left endpoint | 18 | 12 |
| Right endpoint | 18 | 18 |
| Path | 15 | 14 |
| Point | 11 | 7 |

Physical identity is only a sufficient sharing test. All 18 family roots
remain distinct. Reusing the checked body and rebuilding only changed
captures avoids expanding those roots into fresh quoted terms.

## Where work moves

The [cuts](cuts.csv) use the same CLI and heap meter. The 850 million
step eager run also had the queue observer, which it never reached.
At 100 million steps base is still in the earlier transported field at
origin 11738. The restricted and final builds are already at 11452.
Their cumulative allocations at this limit exceed base. Equal
fuel here measures different work. The earlier direct field projection
would open the function before the surrounding comparison needed it.
The fields build also retained about 3.90 GB at 100 million steps.

In a separate [trace](retry.csv) from [retry.patch](retry.patch), keep
the queue intact. Log changes in pending count and retries over 100,000
steps at origin 11452, including an interrupted retry. After the ten
entries, a level-11 comparison costs 194,117,410 steps and allocates
50,755,682,480 bytes, taking the queue from 11 to 12 with no new solution.
A level-10 comparison starts with 32 equations pending. The 650 million
step budget runs out inside assignment with 2,115,528,088 live bytes.
The extra solution counted at the interruption is still inside an
unfinished check.

## Observe a projected result at the right time

The restricted intermediate build (`opmain` in the cuts) predates
[the fix for projecting a function result](../../../decisions/1158_project_transport_results.md).
It could print the unevaluated projection even when conversion needed
a field. The fix immediately exposed the field and restored Sets and
FinSet.Base. In this eager build, Woset stayed at origin 11738 even
after 850 million steps. The stack was computing a free-variable
bound under readback of the line of a field.

Deferring until readback on every input brought Woset to the queue
but FinSet.Base exhausted its budget again. Limiting an eager trial
to 262,144 steps per projection duplicated work and did not reach
the queue in 460 million steps. Tracing revealed repeated projections
on constructor arguments in FinSet, including constructors below two
transports. The expensive Woset case projected a transported function
on a transported lambda. The final evaluator keeps immediate evaluation
for arguments with a visible constructor within eight transports.
A chain of projections can stay suspended otherwise. Reading the
result back still observes the field in either case. The final
measurements retain the same nine guards and distinct input counts
as the restricted build.

## Experiments left out

* Restricting every closure at construction paid for inspecting many
  unused closures. On an earlier `562b287e` diagnostic, entry to the
  selected retry moved from 388,280,448 to 540,036,418 steps.
* An exploratory build at `cdaf1177` with nested substitution but no
  replay of changed primitive heads reached the queue with 5.01 GB
  live. Evaluating just the interval predicates of nested unions still
  ran out of 600 million steps before that queue. Replaying the changed
  heads through the ordinary evaluator covers both of these cases.
* Extending the new representation to standalone substitution as well
  made a repeated level-10 comparison cost 90.45 million steps instead
  of about 18.9 million in the same pilot. Replacing unused captures with
  erased values also changed sharing. A pilot combining that change with
  earlier union traversal ran out at 300 million steps with 11.81 GB live.
  Keep the existing standalone restriction and the original unused slots.

## Completed controls

The [paired CLI runs](paired.csv) use one worker and fresh processes.
Discard one warmup, then alternate root and binary order for seven rounds.
Use medians of the seven per-module measurements and of seven round sums.
Milliseconds are elapsed and MB are decimal allocation from the CLI exit
meter. Each process had to return success with exactly the expected
path, definition count and empty diagnostic stream except for the meter.

| Root | Base ms | Final ms | Base steps | Final steps | Base MB | Final MB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cubes | 337.5 | 337.0 | 1,348,664 | 1,404,053 | 864.28 | 855.58 |
| Cubes.Subtypes | 161.8 | 163.6 | 878,052 | 930,555 | 529.90 | 521.55 |
| Slice.Base | 356.6 | 334.0 | 2,177,294 | 2,338,437 | 1,070.15 | 987.69 |
| Isomorphism | 179.7 | 163.0 | 1,264,581 | 1,070,741 | 618.56 | 530.26 |
| HLevels | 119.7 | 120.9 | 487,821 | 505,361 | 365.79 | 365.27 |
| Data.Nat.Properties | 203.2 | 201.1 | 1,190,043 | 1,190,043 | 511.18 | 511.18 |
| Round | 1,368.4 | 1,324.0 | 7,346,455 | 7,439,190 | 3,959.86 | 3,771.54 |

Total allocation fell 4.8% while steps rose 1.3%. Traversing captures
charges visits even when no body is rebuilt. Two elapsed medians rose.
The 3.2% overall time difference is small on this machine. One additional
[pass in all four modes](modes.csv) got the same checked counts in
reference, cached, projection and native. The per-variant step totals
were identical across modes.

At `bc85b11e`, the ordinary CLI checked all
[60 upstream roots](../2026_12_13_lambda_inspection/checked.csv)
with the listed counts, three workers, reference mode and compact
diagnostics. This includes S2.Properties, Loopspace, Wedge.Base and
Codata.Everything. The same invocation also checked
Categories.Instances.Sets (96 definitions) and Data.FinSet.Base (19).
These checks are separate from the timed runs.

## Reproduction

Use disposable trees from `4e6d5579`. The release binaries use the pinned
OxCaml 5.4.0+ox, the ordinary Dune release profile and the same meters.
The comparisons isolate the changes below from concurrent elaborator
work. The two local control fixtures were Cubical `b150186d` and
standard-library `2a5a0dec`. For Woset and the 62-root run, use the
upstream Cubical checkout `f92da774dd687f717fd0db4e095768e1b73c7a8f`.

Set `HERE` to this directory in the source checkout, `METER` to the
[common meter](../2026_12_13_common_evaluation/measure.patch) and
`HEAP` to the [heap observer](../2026_12_13_woset_assignment/observe.patch).
Use absolute paths. Apply the following changes in order to each tree.

```sh
# Apply a prefix of this list. Use zero for base, two for fields,
# three for opmain, four for eager and all five for final.
git diff 09bbcfbd^ 09bbcfbd -- agda-oxide | git apply -
git diff d944ba1f^ d944ba1f -- agda-oxide | git apply -
git diff a71808a8^ a71808a8 -- agda-oxide | git apply -
git diff 21cdbaf8^ 21cdbaf8 -- agda-oxide | git apply -
git diff bc85b11e^ bc85b11e -- agda-oxide | git apply -

# Use these three patches in all measured trees.
git apply --include=agda-oxide/bin/cli.ml --include=measure.ml "$METER"
git apply "$HERE/exit.patch"
git apply --include=agda-oxide/semantics/core/term.ml "$HEAP"

# Only for queue runs, add queue.patch before building (850 million).
# Only for the later retry trace, add retry.patch to final (650 million).
# git apply "$HERE/queue.patch"
# git apply "$HERE/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
```

Copy the ordinary metered executables to `base.exe` and `final.exe`.
Run the common meter from the workspace with the pinned fixtures present.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./base.exe ./final.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./base.exe ./final.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 "$AGX" check --jobs 1 --eval-mode reference --max-steps "$LIMIT" --include "$UPSTREAM" "$FILE"
```

For the last command select the corresponding executable and step limit.
The diagnostic patches own process I/O only inside the disposable trees.
The queue runs intentionally interrupt with exit 3, and the ordinary
budget cuts and retry trace also exit 3. No production limits change.
