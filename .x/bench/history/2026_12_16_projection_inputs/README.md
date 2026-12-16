# Specialize the hidden inputs of a field call

[Decision](../../../decisions/2193_projection_inputs.md) ·
[Runs](runs.csv) · [Dispatch counts](counts.csv) · [Work](work.csv) ·
[Previous experiment](../2026_12_16_glue_dispatch/README.md)

## Follow the path into the evaluator

Keep the earlier Glue, bound, readback and comparison rules active.
On the 600M Simulation prefix the observed path producer applied
15,563 witnesses, spending 11,808,864 steps. In all 15,471 fused pairs
the consumer selected the first field. The first fields cost 123,768
steps and the second fields cost 2,109,706. The witness and second
field each vetoed a fresh local observation on every visit. Skipping
the second field based on the result selector would lose its charges
and could change cache observations. Keep both evaluations.

Look for smaller producers inside these evaluations. For example, a
four-parameter `Σ.fst` applies four solved metas to eight variables.
Two solutions select variables. Two others apply current functions
to the current point. The checked field body uses only the record.
It is safe to discard the two reads and the two unused results.
The function applications still have to run.

Count such field sites across the checker in `work`. At 100M, among
45,505,902 applications with unique inference, no capture and no surplus,
2,242,174 have the four-parameter projection plan. Of their arguments,
8,958,716 are metas applied to consecutive variables starting at slot
zero, spanning 59,917,880 positions. These counts include candidates
that will fail guards. The earlier Glue offer still counts only its
own fusions, with balances +10,005 and +74,000 on the two prefixes.

## Separate the call sites

The table lives within a record-line scope. The first visit reserves
one of 32 slots. The second can prepare a plan. Change the index alone
in [work.patch](work.patch) and hold the action set, capacity, guards
and entry hook fixed. Indexing by the last parameter's meta separates
unrelated callers of the same projection. The source and all four
live solutions still have to match.

| Simulation | Index | Cold | Prepared | Rejected | Hits |
| --- | --- | ---: | ---: | ---: | ---: |
| 100M | Projection | 358,850 | 144,912 | 71,337 | 1,454,667 |
| 100M | Last meta | 19,767 | 7,193 | 3,275 | 1,808,615 |
| 600M | Last meta | 65,309 | 23,468 | 9,093 | 12,329,472 |

Each hit avoids four collector cells. Count the widths of just the
leaves for which `eval_meta_slice` would have called `bind_slice`.
A plain variable or single-slot projection already uses a direct
read and earns no binding cells. Counts are derived from the live
branch, separately from process allocation.

| Simulation | Pure inputs dropped | Live leaves run | Binding cells avoided | Collector cells avoided |
| --- | ---: | ---: | ---: | ---: |
| 100M | 4,598,298 | 2,636,162 | 21,351,454 | 7,234,460 |
| 600M | 30,877,554 | 18,440,334 | 149,329,746 | 49,317,888 |

Preparation and validation are bounded by four slices of at most
32 variables. A hit traverses the last slice for the key, checks
four code identities and checks readiness through the widest slot.
It removes all four solution walks and the copied binding lists.
Live evaluation and projection costs remain input-dependent.
No rule gives credit for shortening the semantic step budget.

## Whole-process results

Compare `base` with no projection hook, `shared` with the hook off,
and the same `shared` binary with the rule enabled. Each row includes
imports, table creation, all misses and execution. Use three independent
processes per arm at 100M and one elsewhere. Take each column's median
separately. Exclude all instrumentation runs.

| Simulation | Arm | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | No hook | 174,836,659,168 | 27,168,364,864 | 481,509,376 |
| 100M | Off | 174,493,306,233 | 27,168,365,208 | 482,885,632 |
| 100M | On | 171,487,888,150 | 26,457,894,096 | 483,426,304 |
| 600M | No hook | 1,007,659,118,141 | 165,043,258,560 | 1,723,547,648 |
| 600M | Off | 1,005,638,583,419 | 165,043,258,904 | 1,714,372,608 |
| 600M | On | 983,497,141,821 | 160,117,074,760 | 1,703,723,008 |

Against off, instructions fell 1.72% and 2.20%, and allocation fell
2.62% and 2.98%. Against no hook, instructions fell 1.92% and 2.40%.
Peak RSS rose slightly in the short pair. Treat small cross-build
differences with caution, including the apparent benefit of a disabled
hook. The first version (`final`) retested a short spine after the
path check. It spent 175,325,877,249 instructions off and 172,315,771,890
on at 100M. The shared version matches the prefix once for both
candidates and rejects other field arities before the callback.

| Completed input | Hits | First version vs no hook | Shared vs no hook | Shared vs off | Shared allocation vs off |
| --- | ---: | ---: | ---: | ---: | ---: |
| Hexagon | 26,269 | +0.545% | +0.246% | −0.069% | −0.038% |
| Sn | 27,437 | +0.099% | −0.111% | +0.075% | −0.046% |
| Nat | 919 | +0.239% | −0.505% | −0.134% | +0.007% |

Nat prepared 698 plans for 919 hits. Keep the rule opt-in.
A per-scope decision needs to cover preparation, rejected sources
and the short-spine test even in scopes with no successful replay.

## Checks

The shared driver replayed every 997th entrance starting at the first
on Simulation at 100M and on the completed controls. Of the 2,296
samples, 1,864 hits agreed with the ordinary collector on the result,
remaining fuel, depth, depth mark and both observer flags. The other
432 left those counters and flags unchanged. Disable this hook in
the replay state. Structural comparison is expensive on large terms,
so exclude audit instructions from the performance comparison.

All arms agree on stdout and earlier-rule counters within each input
and revision. The three controls finish with exit 0. Simulation stops
with resource exit 3. At 100M the final (origin, solved, metas, pending)
is `11570 64475 68889 33` and at 600M it is `11452 64499 68889 0`.
Neither prefix establishes that Simulation type-checks.

The [native tests](../../../../agda-oxide/jit/eval/projection_inputs_test.ml)
exercise depth and step limits, live receivers and changing code.
The [Agda model](../../../../agda-oxide/jit/eval/projection_inputs.agda)
proves the schedule under the stated classification and slot assumptions.
It does not prove the OCaml recognizer or the driver correct.

## Check the updated checker and restrict recording

Apply the intervening semantics changes through `64e456b3`. Compare
only within this revision. At 100M the earlier Glue rule now fuses
2,318 pairs. The stop counters at both limits are unchanged. Use
`updated` to repeat the unrestricted comparison with shared dispatch.
At 100M and 600M, instructions fell 1.88% and 2.17%, allocation fell
2.61% and 2.98%, and peak RSS rose 4.06% and 2.70%. On Hexagon,
the median of three runs per arm changed from 1,004,994,560 to
1,251,000,320 peak bytes (+24.48%). Instructions rose 0.33% while
allocated bytes fell 0.04%. This peak also occurred with the rule
off in one older build. No causal attribution to a specific GC
phase or retained data structure follows from these measurements.

Use [trigger.patch](trigger.patch) to try two existing signals **before**
allocating the table. `large` uses the capture threshold of the
current scope. It starts 4,096 steps below the entry fuel and can be
reset by a failed capture comparison. `path` waits until the existing
Glue dispatch has prepared a projected path in this scope. It admits
subsequent field work anywhere in the inspection. The path only
selects where to try the rule. All ordinary guards remain mandatory.
There is no extra counter on the candidate-selection path.

| Updated 100M | Prepared | Hits | Instructions | Allocated bytes |
| --- | ---: | ---: | ---: | ---: |
| Off | 0 | 0 | 172,309,671,720 | 26,710,031,264 |
| All | 7,119 | 1,771,834 | 169,161,798,561 | 26,014,182,552 |
| Capture threshold | 5,271 | 1,752,662 | 169,395,188,336 | 26,021,665,536 |
| Prepared path | 3,948 | 1,705,293 | 169,182,022,553 | 26,038,544,824 |

Counts for all scopes come from `recentCount`. Use `filter` for the
whole-process comparisons in this table and below. The path trigger
kept 96.24% of hits, with 44.54% fewer prepared plans. Prefer it for
this experiment. It requires no change to the earlier admission policy.

| Updated 600M | Instructions | Allocated bytes | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| Off | 1,003,334,738,951 | 164,585,536,640 | 1,699,037,184 |
| All | 981,645,048,077 | 159,673,702,312 | 1,738,686,464 |
| Prepared path | 982,016,373,406 | 159,713,456,544 | 1,719,566,336 |

With the path trigger, the long prefix saved 21,318,365,545 retired
instructions (2.12%) and 4,872,080,096 allocated bytes (2.96%).
Peak RSS rose 20,529,152 bytes (1.21%) in this pair. The separate
long census counted 12,188,744 hits from 19,935 prepared plans.

| Completed input | Prepared | Hits | Instructions vs off | Allocation vs off | Peak RSS vs off |
| --- | ---: | ---: | ---: | ---: | ---: |
| Hexagon | 6 | 6,570 | +0.008% | −0.013% | −0.081% |
| Sn | 6 | 9,632 | −0.019% | −0.020% | −0.309% |
| Nat | 0 | 0 | −0.123% | +32 bytes | −0.584% |

Use three fresh processes per arm on Hexagon. Median peak bytes
were 1,005,944,832 off and 1,005,125,632 with the path trigger.
The unrestricted arm of this same executable reached 1,250,164,736
bytes in a single run. On the other inputs use a single pair.
The change on Nat with no hits illustrates the limits of interpreting
small instruction differences. The path-triggered audit on the short
prefix and controls matched 1,722 sampled hits and 345 declines.

After merging the argument-order changes through `8f46ae9f`, repeat
the 100M prefix in `merged`. The path trigger retained the same
1,705,293 hits and stop counters. Instructions changed from
172,427,223,049 to 169,369,029,408 (−1.77%) and allocation from
26,710,031,784 to 26,038,542,944 bytes (−2.51%). Peak RSS rose
0.46% in this pair.

## Reproduce

Use OxCaml 5.4.0+ox, macOS arm64 and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` at `UPSTREAM`.
Use a fresh empty `TREE` outside the checkout. Prepare the same
endpoint-corrected base as the [dispatch trial](../2026_12_16_glue_dispatch/README.md).
Copy the four files **after** applying the old driver.

```sh
OLD="$PWD/.x/bench/history/2026_12_16_glue_segments"
ROUTE="$PWD/.x/bench/history/2026_12_16_glue_dispatch"
HERE="$PWD/.x/bench/history/2026_12_16_projection_inputs"
LIB=agda-oxide/jit/eval
git archive 68532420 | tar -x -C "$TREE"
sed 's/project_transported_path engine st face line/project_transported_path engine st size face line/' \
  "$OLD/driver.patch" | (cd "$TREE" && git apply --no-index -p1)
for file in glue.ml glue.mli glue_opening.ml glue_opening.mli
do
  git show "58e00107:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$OLD/segment.patch" &&
  git apply --no-index -p1 "$ROUTE/route.patch")
```

Stop here for `base`. For `final` and all derived builds add the
new module and the [private driver](driver.patch).

```sh
for file in projection_inputs.ml projection_inputs.mli
do
  git show "64e456b3:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$HERE/driver.patch")
```

* For `work` add [work.patch](work.patch). Set `BY_HEAD=1` only
  for the projection-index comparison. This build temporarily watches
  each producer and counts ordinary binding costs by the executed leaf.
* For `shared` add [shared.patch](shared.patch) to `final` instead.
  The `final`, `shared` and `work` rows predate the private helper rename
  from `input` to `prepare_input` for the production I/O audit.
  The `checked` rows repeat `shared` after the rename and agree on
  all field counts and allocation.
* For `updated` start with `checked` and apply the intervening
  checker changes from the repository root.

```sh
git diff 68532420 64e456b3 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

For `filter` add [trigger.patch](trigger.patch) to `updated`.
Use `TRIGGER=path` for the selected rule, `TRIGGER=large` for
the capture threshold and `TRIGGER=all` for unrestricted history.
The hook is off for `DROP=off` regardless of the trigger.
For `merged` additionally apply `git diff 64e456b3 8f46ae9f -- agda-oxide/semantics`
to `filter` in the same way.

Build each variant separately. Run the following example for
`shared` on the short prefix. For other rows use `root` relative to
`Cubical/`, append `.agda`, and substitute the limit and flags in
[runs.csv](runs.csv). Leave empty flags unset. With `SEG=census`
use `LEFT=count BOUNDS=count`. Read allocated bytes from the final
`stats` column and instructions and peak RSS from `time`.

```sh
cd "$TREE"
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
SEG=on TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0 \
  PAIR=1 READBACK=on PATHS=off LEFT=on BOUNDS=on CUT=0 DROP=on \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

`fields` follows the event order in [the interface](../../../../agda-oxide/jit/eval/projection_inputs.mli).
`samples` gives audited hits and declines. `field_work` follows the
columns of [work.csv](work.csv) up to the last one, which is four
times the hit count. Keep all trial patches in disposable builds.
