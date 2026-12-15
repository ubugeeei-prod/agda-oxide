# Constant path fields and reusable transport bounds

[Decision](../../../decisions/1234_constant_paths.md) · [Exploratory runs](checkpoints.csv) · [Bound table](bounds.csv) · [Samples](samples.csv)

Use the pinned OxCaml 5.4.0+ox on Darwin arm64. Compare release builds
of `2e9999a3` with and without the [evaluator](../../../../agda-oxide/semantics/core/eval/eval.ml)
changes through `0f0bf6ce`. Keep elaboration, renaming, JIT and the CLI at
the same revision. All measurements use one worker except for the
separate 62-root checks.

## What remained at the first guard

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` and
`Cubical/Relation/Binary/Order/Woset/Simulation.agda` in reference mode.
At origin 11452 through the completed level-11 retry, count the work
under the [same observation boundary](../2026_12_14_glue_opening/README.md).
Every Glue transport outside the direct case reads the equivalence
back once. Visits include all calls to `quote_part` at that origin.

| Change | Transports | Direct | Readbacks | Visits |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 78,093 | 69,416 | 8,677 | 3,131,033 |
| [Last argument](last_argument.patch) only | 78,093 | 77,931 | 162 | 1,785,659 |
| [Combined](count.patch) | 78,183 | 78,021 | 162 | 1,083,679 |

All 8,677 misses in a separate shape trace involved a projection
of the shared system. The family lambda had eight captures, live
mask 222 and a five-cell branch environment. A partial application
held the pair as its most recent argument in 8,515 cases. The
identity test leaves the remaining 162 on ordinary readback.

The combined trace counted 78,021 uses of fixed base lines and 153,905
constant path field selections. This includes openings inside other
operations. Count each selection before testing for an applied record.
The number of Glue transports increases by 90. Total readback visits
fall by 65.4%. Keep the trace counters separate from timing and heap
measurements.

The [step sample](sample.patch) with the last-argument change through
the later assignment takes the immediate caller of `Term.tick` at
multiples of 131,072 remaining steps. Of 2,269 samples, 721 come from
conversion, 412 from case bodies and 317 from variable bounds. Multi-step
charges can cross a sampling point. These shares describe charged work.
They do not measure time spent in the functions.

## Experiments

Use the same guard, assignment and later assignment for every row.
The table below reports the last of the three. GB are decimal.
The exploratory builds include switches and diagnostic probes. Compare
the final release builds for timing and allocation.

| Variant | Change | Steps | Allocated GB |
| --- | --- | ---: | ---: |
| start | Baseline | 299,938,695 | 92.055 |
| minimal | Check the last argument | 297,430,254 | 90.290 |
| map4 | Also keep four bounds per bucket | 282,870,591 | 90.374 |
| const_full | Last argument and constant field only | 293,314,464 | 90.262 |
| long_held | Add compact base lines to map4 | 278,336,661 | 89.437 |
| mix | Add the constant field to long_held | 274,926,327 | 89.419 |
| candidate | Require both captures in the validated tail | 274,928,498 | 89.720 |

The first field experiment recognized no cases before exposing the outer
path lambda. Applying it immediately after that opening let the guard
inspect the actual projected path. Computing an independent path under
a captured identity function saved another 495,957 steps through the
guard in isolation. The extra partial evaluation and fallback cases
are omitted.

The [table sweep](bounds.patch) uses the last-argument change, a fixed
hash budget and the same single guard. `cost` counts steps paid by
descendants before admitting the subtree. Four entries per bucket
save 2,987,637 steps at the same 256-slot capacity. Eight entries in
each of 128 buckets save another 535,188 steps at four times the
capacity. Skipping every result below eight steps loses work on both
the one-entry and eight-entry tables. Keep 256 slots and skip leaves.

## Matched Woset returns

At the [first guard](guard.csv), 11 pending equations become 12. The next two
checkpoints solve two metas and one meta respectively. Compare cumulative
work at the same origins and binder levels. Each build repeats the
same step and byte counts across the fresh processes.

| Return | Origin / level | Solved / metas | Pending | Before steps | After steps | Before GB | After GB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Guard | 11452 / 11 | 64844 / 69283 | 12 | 68,194,127 | 59,959,616 | 18.299 | 17.630 |
| Assignment | 11452 / 10 | 64846 / 69283 | 32 | 117,082,854 | 105,002,778 | 33.507 | 32.237 |
| Later assignment | 11577 / 9 | 64879 / 69284 | 65 | 299,938,695 | 274,928,498 | 92.055 | 88.753 |

Alternate executable order. Median CPU time in [five early pairs](assign.csv)
falls from 10.237 to 9.851 seconds (3.8%). The second pair is slower.
In [three later pairs](later.csv) median CPU time falls from 27.672 to
27.086 seconds (2.1%). All three updated runs use less CPU than their
matched baseline. The later pairs were run
after the other local builds and checks finished. The machine was shared
throughout. Elapsed time and CPU time can vary with concurrent use.

The retained heap after a full collection falls from 109,635,184 to
109,199,976 bytes at the early assignment and from 796,124,280 to
762,161,832 bytes at the later assignment (4.3%). This measures live
data at the return. Peak RSS remains unknown.

The earlier implementation at `13e63346` ran while other builds and
checks were active. The median CPU time rises from 11.842 to 11.935
seconds in [five pairs](initial_assign.csv). In [three later pairs](initial_later.csv)
the median falls from 31.390 to 30.191 seconds even though two pairs
are slower. It allocated 89,719,560,232 bytes at that return. The final
helper changes save another 966,986,032 bytes at the same step count.

The retry observer intentionally exits with status 3. Separately,
without this observer the full input still exhausts 650 million steps
with status 3 in reference and native mode. The measured prefixes
cannot establish a speedup for completing the file.

## Completed checks

In [seven rounds](pairs.csv) following a warm-up, alternate input and
executable order. Require each exact path and definition count. Sum six
inputs per round and take the median for each column.

| Build | Wall seconds | CPU seconds | Allocated bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| base | 1.357839 | 1.347584 | 3,691,799,776 | 7,130,574 |
| local | 1.360609 | 1.347166 | 3,688,236,552 | 7,076,491 |

All five Cubical inputs save steps and allocated bytes. Slice.Base
saves 40,157 steps, Subtypes 8,018 and Cubes 4,917. Data.Nat.Properties
is unchanged in both metrics. Wall time increases by 2.770 ms in total.
The small timing differences are inconclusive. The [four-mode run](modes.csv)
gives identical step counts within each build, including 427 family hits
and 365 native hits in native mode. Reference, cached and native wall
time rise slightly in that single run.

Before passing state explicitly through the record checks and separating
bucket lookup from the recursive walk, the [same six inputs](initial_pairs.csv)
allocated 3,696,071,800 bytes at the same step count. This was 4,272,024
bytes above baseline. The final version saves 3,563,224 bytes relative
to baseline. The [initial mode check](initial_modes.csv) includes this
regression.

The [60 upstream inputs](../2026_12_13_lambda_inspection/checked.csv)
plus Categories.Instances.Sets and Data.FinSet.Base all match their
expected summaries, 62 roots and 3,247 definitions with three workers.
This includes the reference comparison build and integrated native build
at `13e63346` and the release native comparison after the helper change.

## Replay

Set `HERE` to this directory's absolute path, `PREV` to
`$HERE/../2026_12_14_glue_opening`, `SUSP` to
`$HERE/../2026_12_14_suspended_record_families` and `UPSTREAM` to
the pinned Cubical checkout. Start two disposable trees at `2e9999a3`.
Apply the first command only in the second tree. For the initial variant
substitute `13e63346` for `0f0bf6ce`. Only the evaluator changes.

```sh
git diff 2e9999a3 0f0bf6ce -- agda-oxide/semantics/core/eval.ml | git apply -
git apply --include=measure.ml "$HERE/../2026_12_13_common_evaluation/measure.patch"
git apply "$PREV/cli.patch"
git apply "$HERE/../2026_12_14_pending_paths/exit.patch"
git apply "$SUSP/drivers.patch"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
ocamlopt -I +unix unix.cmxa control_modes.ml -o control_modes
ocamlopt -I +unix unix.cmxa assign.ml -o assign
git apply "$HERE/../2026_12_14_path_line_demand/later.patch"
ocamlopt -I +unix unix.cmxa assign.ml -o later
```

Copy the resulting executables to `base.exe` and `local.exe`.
Run the following in a workspace containing the pinned fixtures and
the drivers. For the full Woset file use the same check command as
below without `CUT` and without the retry observer. Use native mode on
the separately built integrated binary.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./base.exe ./local.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./base.exe ./local.exe
./control_modes ./local.exe "$UPSTREAM" native
```

Add the [retry observer](../2026_12_14_suspended_record_families/retry.patch)
in each disposable tree, rebuild and copy the binaries as `mark.exe`
and `finalmark.exe`. The last command prints all three returns with
`AGX` set to either marked executable. Keep the path spelling identical
in each comparison.

```sh
git apply "$SUSP/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
CUT=assign ./assign "$UPSTREAM" ./mark.exe ./finalmark.exe
CUT=later ./later "$UPSTREAM" ./mark.exe ./finalmark.exe
CUT=later "$AGX" check --jobs 1 --eval-mode reference --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For separate diagnostics use these patches after the retry observer.
Rebuild and use the last command with the indicated cut.

* Baseline and last argument only, `CUT=guard`. Apply
  `$PREV/counts.patch` to the baseline with or without
  [last_argument.patch](last_argument.patch).
* Combined, `CUT=guard`. Apply [count.patch](count.patch) to the
  updated evaluator. Columns count transports, direct openings,
  fixed bases, projected fields and visits in that order.
* Bound sweep, `CUT=guard`. Apply [bounds.patch](bounds.patch) to
  the baseline. Set `WAYS`, `BUCKETS` and `COST` from each row of
  [bounds.csv](bounds.csv). The patch includes the last argument.
* Samples, `CUT=later`. Apply [last_argument.patch](last_argument.patch)
  and [sample.patch](sample.patch) to the baseline. Count the first
  caller following the tick frame at each sample. The original trace
  also printed four example base lines without charging any steps.
