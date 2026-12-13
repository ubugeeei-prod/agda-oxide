# Blocked calls in Cubical's Woset simulation

Use the [read guard](../../../decisions/1185_blocked_reads.md) on
`1678998d`, including the preceding change to Cubical closure readback.
The two release builds differ only in the core runtime changes in the
commit adding this directory. The observation is inside the original
file at Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Run one worker in reference mode with OxCaml 5.4.0+ox on Darwin arm64.

## Stop after the same postponement

In both runs the level-11 retry at origin 11452 goes from 11 to 12
pending equations, with 64,844 solutions and 69,283 metas. The original
read spends 19,013,952 and 175,103,435 steps on the carrier and family
before reaching the accessibility witness in argument eight. That
argument is an application of a solved meta. An earlier split already
observed the flexible result against a permanently blocked call.

| Counter | Baseline | Guard |
| --- | ---: | ---: |
| Fuel at entry | 466,164,541 | 466,164,537 |
| Steps in the retry | 194,117,410 | 8 |
| Bytes allocated in the retry | 50,757,808,792 | 6,768 |
| Steps from process input to the cut | 377,952,869 | 183,835,471 |
| Allocated bytes through the cut | 97,307,841,016 | 46,550,029,816 |
| Live heap bytes after a full collection | 413,967,472 | 413,967,464 |

The trace includes observer overhead. Live heap excludes memory
outside the runtime and is not a peak. Both stops deliberately return
resource status 3. The default 100M limit cannot reach this retry.
With the observer allowed to continue, the guard alone exhausts 650M
steps during a level-10 retry with 32 pending equations. That retry
consumes the remaining 346,703,287 steps. No Woset check completed.

## Completed controls

[Seven paired rounds](pairs.csv) in fresh processes follow one warm-up.
Reverse the binary and module order on alternating rounds. Take the
median of each round's sum across six roots. The wall time went from
1.442046 to 1.446871 s (+0.33%) and CPU time from 1.429549 to
1.433303 s. Allocation went from 3,773,452,032 to 3,773,447,096 bytes.
Steps rose from 7,434,076 to 7,434,135. There is no general speedup on
this set. [Four modes](modes.csv) matched the expected output of each
root. The family and native hit totals in native mode stayed at 427
and 365. These counts do not measure time saved by specialization.

The integrated development build on `b979d1f5` with the guard checked
the [60 earlier roots](../2026_12_13_lambda_inspection/checked.csv),
`Cubical/Categories/Instances/Sets.agda` (96 definitions) and
`Cubical/Data/FinSet/Base.agda` (19) with three reference workers.
All 62 counts matched, totaling 3,247 definitions.

## Replay

Start two disposable trees at `1678998d`. Set `CHANGE` to the commit
adding this directory, `HERE` to its absolute path and `UPSTREAM` to
the pinned Cubical checkout. Apply the runtime diff only to the second
tree. Use the common [meter](../2026_12_13_common_evaluation/measure.patch)
and [exit observer](../2026_12_14_pending_paths/exit.patch) on both.

```sh
git diff "$CHANGE^" "$CHANGE" -- agda-oxide/semantics/core | git apply -
git apply --include=agda-oxide/bin/cli.ml --include=measure.ml "$HERE/../2026_12_13_common_evaluation/measure.patch"
git apply "$HERE/../2026_12_14_pending_paths/exit.patch"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
```

Copy the two binaries as baseline.exe and direct.exe. Run the meter
from the workspace with the pinned fixture checkouts.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./baseline.exe ./direct.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./baseline.exe ./direct.exe
```

For the retry numbers, add [the trace](retry.patch) to both metered
trees and rebuild. Run each from the same directory. Unset `CUT` to
continue to the step limit. The origin and queue filters belong to
the disposable observer only.

```sh
git apply "$HERE/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
CUT=1 "$AGX" check --jobs 1 --eval-mode reference --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```
