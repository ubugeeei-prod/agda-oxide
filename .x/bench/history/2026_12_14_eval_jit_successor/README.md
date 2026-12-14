# EvalJIT successor sharing on Woset

[Decision 1292](../../../decisions/1292_eval_jit_successor.md) ·
[Level planner](../../../../agda-oxide/semantics/jit/eval/rigid_level.mli) ·
[Previous maximum experiment](../2026_12_14_eval_jit_reuse/README.md)

## What can be shared?

The [input survey](../2026_12_14_eval_jit_reuse/operands.csv) found
two successors of slot 2 at instructions 4 and 7 of body 4620. Both
used a bare rigid on every observed entry. One normal successor of
`x` builds a pair `(x, 1)`, a singleton list and an outer `VLevel`.
For two uses, one shared pair removes one three-word allocation.
Retain the other five blocks. Sharing the list or level changes
fuel in the closure capture matcher.

Compare two scenarios with the four previous maximum guards and
the same two selected leaves in the same 16 bodies. The short
forecast (`base`) executes both ordinary successors. The long
forecast (`atom`) binds a guarded pair once per activation and
uses two fresh constructors. A miss runs the complete operation
at each original site. The plugin source grows from 15,209 to
15,460 bytes. Both plugins have 72,824 bytes on this build.

## Matched progress

Use one checker worker, OxCaml 5.4.0+ox on arm64 macOS, and the
same Woset Simulation input as before. Each process starts fresh.
The early marker has 43,265,742 evaluator steps and 1,420,215
accepted body entries. The eighth retry has 523,636,858 steps
and 20,637,792 entries. The performance configurations all have
19 outer misses. Check the marker sequence, fuel, pending goals,
retry records, code digest, batch size and resource exit status 3.
These are bounded prefixes with a deliberate budget stop.

Measure the checker and its child compiler separately with macOS
`/usr/bin/time -lp`. Sum retired instructions within a sample.
The total includes startup, planning, native loading, execution,
and collections. It excludes other processes such as the assembler
and linker. Ignore elapsed time. Count cumulative allocation and
sample GC statistics at the marker before the forced final collection.
A lower cumulative allocation need not reduce peak memory.

### Priced comparison

| Prefix | Base instructions | Atom instructions | Change | Bytes saved |
| --- | ---: | ---: | ---: | ---: |
| [Early, median of three](priced_guard.csv) | 89,109,738,307 | 89,144,059,698 | +0.039% | 3,336,808 |
| [Eighth, forward](priced_long.csv) | 983,159,064,380 | 982,752,535,699 | −0.041% | 48,525,880 |
| [Eighth, reverse](priced_long.csv) | 1,016,559,122,677 | 992,738,664,679 | −2.343% | 48,525,880 |

The three short pairs cost 0.039–0.078% more in total. The checker
saved 9.8–22.0 million instructions but the child compiler added
45.1–91.3 million. Both longer pairs cost less in total. The
control checker alone varied by 33.46 billion instructions. The
observed long-run differences do not establish a reliable speedup.

At 139,191 and 2,022,069 entries the predicted savings are
3,340,584 and 48,529,656 bytes. Both measured differences are
3,776 bytes smaller. The long reduction is about 0.0285% of the
170.38 GB cumulative control allocation.

| Prefix | Minor collections, base → atom | Major collections | Promoted words, base → atom |
| --- | --- | ---: | --- |
| Early | 1,455 → 1,455 | 14 | 128,183,082 → 128,388,795 |
| Eighth | 20,275 → 20,270 | 37 | 1,587,132,151 → 1,586,735,463 |

The short prefix promotes more words even though it allocates less.
Within each variant the two long samples match in allocation, both
collection counts, promoted words, major words and compactions.
Nevertheless the checker count for `atom` varies by 9.97 billion
instructions. Collection counts alone cannot explain the variation.
The counters do not measure collector instructions separately.

### Isolated generated pair

Append two entries to the same plugin. Both bind the same input
environment and return both levels under a common neutral wrapper.
One invokes the original operations and the other uses the shared
atom. At the first accepted live entry check values, fuel, depth,
distinct levels and distinct lists. Only the specialized hit should
share its element. Repeat the checks with a different rigid, a rigid
with an argument and a closed level. Exercise one entry **8,388,608**
times on scratch state and retain each output through
`Sys.opaque_identity`. Check that the loop spends no evaluator fuel.

For each [paired probe](priced_guard.csv), divide the checker
instruction difference by the repetition count. This includes
unrelated process variability and GC work. The three estimates
are 95.54, 100.79 and 95.39 fewer instructions **per pair**. Loop
allocation drops from 2,080,374,864 to 1,879,048,272 bytes, exactly
24 bytes per pair. The whole-process samples above have no such loop.

## Fit a provisional price

The [calibration build](calibrate.patch) admitted every predicted
two-use shift in this batch. Its emitted list constructor did not yet
include the explicit opacity barrier. In the [three short runs](guard.csv)
the isolated savings were 98.47, 97.44 and 94.46 instructions per
pair. Use the smallest floored value, **94**, and the largest
observed extra compiler count, **41,179,633**, once per pair of sites.
The latter underestimated the later compiler deltas. These constants
live only in the experiment. A different shape or a material miss rate
needs its own estimate.

The [recording](../2026_12_14_eval_jit_admission/recording.csv)
contains 178 visits per 11,463-step window. In the [priced trial](trial.patch)
charge one group only when the number of uses is two and

```text
min(forecast, remaining_fuel / 11463) × 178 × 94 > 41179633
```

The [boundary cases](conformance.csv) check 2,461 windows (41,177,452
instructions, rejected) and 2,462 (41,194,184, accepted). The two
forecasts are 837 and 12,168 windows. Run each forecast to both
markers. The horizon is supplied offline. The driver keeps maximum
admission constant across these scenarios.

In the [long calibration](long.csv), `off` also removes all four
maximum guards. Relative to `off`, maxima alone saved 1.27 GB and
reduced total instructions by 0.38% and 0.50%. Adding successors
changed the total by +0.674% and −0.003% relative to maxima alone.
The extra allocation saving was 48,526,176 bytes in both orders.
Keep the initial and priced measurements separate.

## Correctness and preparation

[Calibration](verify.csv), [priced admission](conformance.csv) and
the [final planner recheck](recheck.csv) compare 7,123 sampled
entries per configuration. Compare private interpreted and generated
results, including blockers, fuel, depth and failures, with ordinary
evaluation. Continue with the ordinary result. Test two step failures,
one depth failure and rejection with insufficient depth. Performance
samples instead take the generated result directly in the private
TrustedEval process.

The final implementation also removes two temporary conversions from
the maximum-only API. The [recheck](recheck.csv) preserved the emitted
source digests, progress, GC counts and allocation differences. Its
single short pair increased total instructions by 0.049% and its
isolated estimate was 133.79 fewer instructions per pair.

Measure 512 preparations per input with [this driver](planner.patch).
Verify the same ordered slots, guard identities and first uses before
measuring. All 32 hints are bare and equal. Every `stride`th site
uses slot 0 and a cycling second slot. Require at least two uses per
group. Inputs are built once and each call returns an owned plan.
The [bytes per call](planner.csv) include grouping and output.

| Instructions | Stride | Previous | Via conversion | Direct |
| --- | ---: | ---: | ---: | ---: |
| 5 | 1 | 1,000 | 1,496 | 1,000 |
| 32 | 1 | 3,160 | 4,736 | 3,160 |
| 512 | 8 | 12,368 | 22,392 | 12,368 |
| 512 | 1 | 37,456 | 58,232 | 37,456 |

## Replay

Use a disposable extraction of
`0ae0b77afd95fcf6a304264c119b098e4deba52e` outside any other Git
tree. Use the pinned switch with `OPAM_SWITCH_PREFIX` set and access to
the macOS instruction counters. Set `HERE` to the absolute path of
this history directory in the project checkout and `UPSTREAM` to
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The private checker builds and loads native code. Keep these patches
out of the installed checker.

```sh
ROOT="$HERE/../../../.."
PREVIOUS="$HERE/../2026_12_14_eval_jit_reuse"
git -C "$ROOT" archive 49b05018 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$HERE/../2026_12_14_eval_jit_rules/integration.patch"
git apply "$HERE/../2026_12_14_eval_jit_schedules/woset.patch"
git apply "$PREVIOUS/shared.patch"
git apply "$PREVIOUS/admit.patch"
git apply "$HERE/trial.patch"
git apply "$HERE/prepare.patch"
git apply "$HERE/calibrate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe successor.exe
ocamlopt -I +unix unix.cmxa counts.ml -o retire
./retire guard 3 base,atom,probe_base,probe_atom >guard.csv
./retire guard 1 verify_base,verify_atom >verify.csv
./retire eighth 2 off,base,atom >long.csv

git apply -R "$HERE/calibrate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe accepted.exe
ocamlopt -I +unix unix.cmxa counts.ml -o prices
./prices guard 1 below,above,verify_base,verify_atom >conformance.csv
./prices guard 3 base,atom,probe_base,probe_atom >priced_guard.csv
./prices eighth 2 base,atom >priced_long.csv

git apply -R "$HERE/prepare.patch"
git apply "$HERE/planner.patch"
git -C "$ROOT" show 8831a88a:agda-oxide/semantics/jit/eval/rigid_maximum.ml >planning/previous.ml
dune build --root . --profile release agda-oxide/bin/agx.exe planning/allocations.exe
mv accepted.exe earlier.exe
cp _build/default/agda-oxide/bin/agx.exe accepted.exe
./prices guard 1 verify_base,verify_atom,base,atom,probe_base,probe_atom >recheck.csv
_build/default/planning/allocations.exe >planner.csv
```
