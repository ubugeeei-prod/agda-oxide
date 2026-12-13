# Repeated comparisons in one retry pass

The [decision](../../../decisions/1187_completed_retries.md) describes the conditions
for reuse. Use the pinned Cubical checkout, OxCaml 5.4.0+ox release
builds and disposable CLI meters from the [blocked call
experiment](../2026_12_14_blocked_reads/README.md). Runtime deltas
are isolated on `1678998d` to exclude concurrent work on main.

## Woset simulation

Compare the same level-11 retry at origin 11452 with 69,283 metas.
It moves the queue from 11 to 12 entries at 64,844 solved in every
build. The first three columns below are cumulative through its return.
Live bytes are measured after a forced full collection at that point.

| Change | Steps | Allocated bytes | Live bytes | Steps in this retry |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 377,952,869 | 97,307,841,016 | 413,967,472 | 194,117,410 |
| Blocked call guard | 183,835,471 | 46,550,029,816 | 413,967,464 | 8 |
| Also share sparse solutions | 143,640,557 | — | — | 8 |
| Also reuse completed retries | 122,553,307 | 29,099,363,704 | 103,162,744 | 8 |

The sparse row uses a continuing trace without stopping for collection.
A trial keeping just the preceding success reached this point at the
same 143,640,557 steps. Small comparisons intervene between the large
ones. A window of eight expensive returns per unchanged state reaches
the same point 21,087,250 steps earlier.

In the [continuing traces](retries.csv), the observer reports retries
over 100,000 steps or changing the pending count at that origin. The
count drops from 57 to 43. The missing 14 calls cost 42,174,514 steps
combined. Their replacements charge one each. The [level-10
assignment](../2026_12_14_sparse_solutions/README.md) still takes
2,521,021 steps, finishes with 64,846 solved and 32 pending, and
returns after 223,448,320 cumulative steps instead of 265,622,820.

The reference and native runs both exhaust the 650M budget with status
3. The default 100M check on the integrated build also exhausts its
budget. The cumulative savings above apply to a matching intermediate
state, not to a completed file. The live heap figures do not measure
peak memory.

## Completed controls

[Seven rounds](pairs.csv) alternate both module and binary order after
a warm-up. Each row below is the median of the per-round totals over
six roots in reference mode with one worker on a shared host.

| Build | Wall seconds | CPU seconds | Bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| baseline | 1.348721 | 1.338874 | 3,773,452,032 | 7,434,076 |
| sparse | 1.315016 | 1.306320 | 3,710,709,848 | 7,390,550 |
| pass | 1.311052 | 1.301686 | 3,710,148,168 | 7,390,550 |

The main improvement is Slice.Base, from 0.341086 to 0.305192 seconds.
HLevels rises from 0.121633 to 0.122524 seconds. Four other Cubical
controls each allocate 0.43–0.49 MB more than baseline. The last change
alone saves no steps on these six roots. In a [separate three-round
trial](traversal.csv), carrying the cursor in a tail-recursive pass
instead of capturing refs in List.iter saved 1,377,672 bytes with
essentially unchanged CPU time.

[Four modes](modes.csv) check the same definition counts. The integrated
development build on `3681dc1c` with this change also matched the output
of all [62 roots](../2026_12_14_blocked_reads/README.md#completed-controls)
in reference mode with three workers, totaling 3,247 definitions.

## What remains for EvalJIT?

The [native trace](samples.csv) samples the immediate caller of
`Term.tick` every 4,194,304 remaining steps, including the final failed
tick. This measures charged work, not CPU time. All 155 samples show
273 family hits and 259 native hits. The hit deltas were zero in all
32 observed retries selected by [the profile](profile.patch).
The existing native Boolean family selector sees no more hits in
this interval. This does not measure other possible specializations.

Of the 102 samples after the level-10 return, 36 come from variable
bound search, 22 from case-body evaluation and 21 from unification.
The last sample has origin 11577 with 64,879 solutions, 69,284 metas
and 65 pending equations. Investigate repeated bounds in the common
evaluator first. For a future generated evaluator, measure whether
the same case tree and argument shapes recur at runtime and whether
they justify guards and compilation cost.

## Replay

Use the setup in the blocked call experiment. The baseline has its
CLI meters only. For sparse add the runtime diffs of `b9e1d4dc` and
`3681dc1c`. For pass also apply the commit adding this directory.
Use only the indicated files to avoid unrelated changes to the tests.

```sh
git diff b9e1d4dc^ b9e1d4dc -- agda-oxide/semantics/core/{term,eval,unify}.ml | git apply -
git diff 3681dc1c^ 3681dc1c -- agda-oxide/semantics/core/{term,eval,rename}.ml agda-oxide/semantics/core/rename.mli | git apply -
git diff "$CHANGE^" "$CHANGE" -- agda-oxide/semantics/core/unify.ml | git apply -
dune build --profile release agda-oxide/bin/agx.exe
```

Use the copied binaries with the meter from the workspace.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./baseline.exe ./sparse.exe ./pass.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./baseline.exe ./sparse.exe ./pass.exe
```

For continuing traces apply the same [retry
observer](../2026_12_14_blocked_reads/retry.patch) to the sparse and
pass trees and rebuild. Use the 650M command with `CUT` unset, then
repeat on pass with `CUT=1` for the collection. For the native samples
apply [profile.patch](profile.patch) after the retry patch and rebuild.
This installs the observer and its log summarizer in the disposable
tree. Use `--eval-mode native` with `CUT` unset, save stderr and run
`ocaml samples.ml profile.log` there. The split in the summarizer is
the remaining fuel at the end of the measured assignment.
