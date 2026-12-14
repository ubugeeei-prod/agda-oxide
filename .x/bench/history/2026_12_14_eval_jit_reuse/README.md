# EvalJIT input guards on Woset level maxima

[Decision 1289](../../../decisions/1289_eval_jit_reuse.md) ·
[Planner](../../../../agda-oxide/semantics/jit/eval/rigid_maximum.mli) ·
[Schedule pricing](../2026_12_14_eval_jit_schedules/README.md)

The two most frequent maximum operations use the same live input pair.
Specializing that pair alone saves 1.18 GB of cumulative allocation by
the eighth retry. Four guards save 1.27 GB. The generated pair costs
less on a hit in isolation. The whole-checker samples do not establish
a consistent reduction in retired instructions.

## Compare the same progress

Use the same one-worker Cubical Woset Simulation experiment and
OxCaml 5.4.0+ox on arm64 macOS as in the schedule study. Hold fixed
the 16 selected bodies, 218 instructions and two additional leaves
sharing one function. The control `off` runs that EvalJIT with ordinary
level operations and no input profiling. The trial includes recording,
planning, code emission, compilation, loading and repeated execution.

The driver checks the expected budget error, exit status 3, marker
sequence and, on the longer run, eight retries. The early stop is
43,265,742 evaluator steps with 1,420,215 enclosing body hits. The
later stop is 523,636,858 steps with 20,637,792 hits. Each native
performance sample has 19 outer misses. These are bounded prefixes
of the check. Neither establishes that Woset type checks.

Count the checker and its `ocamlopt -O3 -shared` child separately
using macOS `/usr/bin/time -lp`. Sum the counts in each sample before
taking medians. Startup, loading and collections are included. Other
children such as the assembler and linker are excluded. Concurrent
work varies on this machine. We exclude elapsed time from adoption decisions.
Allocation is cumulative bytes at the marker, distinct from live
or peak memory. The numerical prices are local to the driver.

## What the inputs permit

[Observe](observe.patch) the ten direct level instructions at accepted
body entries, before the body runs. The short interpreted and native
rows match. Collect the long [operand counts](operands.csv) with the
plan interpreter. The counts below project the guards onto these
inputs. They are independent of the pricing driver, which has no such
counters. A pair with two uses counts twice in the last two columns.

| Body | Slots | Uses | Entries at eighth retry | Eligible positions | Folds |
| --- | --- | ---: | ---: | ---: | ---: |
| 50 | 3, 2 | 2 | 3,227,373 | 6,454,746 | 6,412,882 |
| 1544 | 5, 3 | 2 | 118,514 | 237,028 | 237,028 |
| 1544 | 9, 5 | 1 | 118,514 | 118,514 | 118,514 |
| 1543 | 9, 5 | 1 | 118,514 | 118,514 | 118,514 |
| Total | | 6 | | 6,928,802 | 6,886,938 |

For body 50 the two inputs are the same bare rigid on 221,090 of
222,534 short entries and 3,206,441 of 3,227,373 long entries. The
other entries need both fallbacks. At two more maximum sites the
inputs are consistently a level and a rigid. The two successor sites
in body 4620 see 2,022,069 bare rigids each on the long prefix. None
of those four sites is included. A successful fold has zero evaluator
fuel cost in either implementation. The number of eliminated generic
calls is independent of the budget step count.

## Price the guard at preparation

Start by [admitting all four tests](calibrate.patch)
in the [private compiler](shared.patch). A live check remains at each
pair's first use. On the [short calibration](guard.csv) the median
checker counts are 86,581,275,932 and 86,430,929,144. Divide their
difference by 477,764 attempts including 2,888 fallbacks and round
down to **314** instructions saved per use. Divide the median compiler
increase of 85,082,299 by four and round up to **21,270,575** per
guard. These are pooled estimates that already include misses and
the emitted branches. They cannot separate the cost of each branch
from setup. The [two longer calibration pairs](eighth.csv) reduce
combined instructions by 0.29% and 0.57%.

[Group the sites](admit.patch) before emitting the final plugin.
Use the [observed visits](../2026_12_14_eval_jit_admission/recording.csv)
over 11,463 steps and 1,696 retained body entries. Estimate hits as
visits times uses. Require the forecast times hits times 314 to
exceed the group fee. Cap the forecast at remaining fuel divided by
11,463. The two forecasts use the previous study's horizons. Both
are scenarios chosen offline.

| Body | Visits | Uses per guard | First profitable window | 837 windows (`priced`) | 12,168 windows (`late`) |
| --- | ---: | ---: | ---: | --- | --- |
| 50 | 253 | 2 | 134 | yes | yes |
| 1544 | 11 | 2 | 3,080 | no | yes |
| 1544 and 1543, separately | 11 | 1 | 6,159 | no | yes |

The existing `admitted`, `prices` and `shared_bytes` fields count
the earlier leaf schedules. The driver checks the new `reuse` rows
and source digests separately. The three sources have 14,715,
14,851 and 15,209 bytes. All three plugins have 72,824 bytes.

## Results with grouped admission

Each percentage is the change in combined retired instructions from
`off` at the same marker. For the short run use medians of three
samples per variant. Keep both long runs separate.

| Sample | Control | One guard | Change | Four guards | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Guard](prices.csv) | 89,423,492,807 | 89,222,976,652 | −0.224% | 89,415,022,900 | −0.009% |
| [Eighth, forward](long.csv) | 987,238,257,095 | 995,436,133,491 | +0.830% | 999,311,161,785 | +1.223% |
| [Eighth, reverse](reverse.csv) | 1,011,379,210,375 | 1,028,783,693,779 | +1.721% | 998,200,562,897 | −1.303% |

One of three short pairs regressed for each strategy, by 0.021%
and 0.057% respectively. The long one-guard counts increased in
both orders. The four-guard change reversed sign. The control itself
varied by 24.14 billion instructions. These observations do not
identify the cause or justify enabling either price policy by default.

Median cumulative savings at the early stop were 81,334,456 and
87,344,368 bytes. Both longer orders saved exactly 1,179,943,624
and 1,267,163,776 bytes respectively. The long control allocated
171,642,968,856 bytes. No drop in peak memory follows from this.

## Isolate the actual input pair

In a separate [diagnostic build](isolate.patch) append two entries
to one plugin. Emit the two maxima of body 50 with and without their
shared test. Use the same neutral wrapper to retain both outputs.
On the first actual matching or nonmatching input, compare values,
fuel and depth on separate scratch states. Repeat one entry 8,388,608
times, keep the result opaque and check cumulative fuel and depth.
All measured loops spent zero fuel on these inputs. Other guard
misses can consume fuel.

Subtract the ordinary checker instruction count from the specialized
one and divide by 16,777,216 maxima. This estimates work from matched
processes, including collection and unrelated checker variability.
The allocation difference uses only the repetition loop.

| Input | [Forward](isolate.csv) instructions per maximum | [Reverse](isolate_reverse.csv) instructions per maximum | Bytes per maximum in both orders |
| --- | ---: | ---: | ---: |
| Same bare rigid | −505.02 | −475.77 | −184 |
| Rigid and level | +21.70 | +0.48 | 0 |

Multiplying 6,886,938 predicted hits by 184 gives 1,267,196,592
bytes, 32,816 above the observed whole-run reduction. The agreement
supports the allocation explanation. It does not give a reliable
whole-run instruction forecast.

## Conformance and fallback

The [initial](verify.csv) and [grouped](conformance.csv) checks
compare 7,123 sampled entries per configuration. The interpreter
and native code run on private evaluator state. Compare the returned
value including blockers, remaining fuel, depth and resource errors
against ordinary evaluation. The checker continues with the ordinary
result. Also check two fuel failures, a depth failure and rejection
with insufficient depth. This is sampled evidence for TrustedEval.

The [fallback run](fallback.csv) uses the general driver with all
14 additional leaves. Reference, stale guards, a missing compiler
and interpreted plans reach the same early marker. Stale guards
yield no body hits, and the missing compiler incurs one rejection.
Keep these rows separate from the instruction comparison.

## Replay

Start in a disposable extraction of
`0ae0b77afd95fcf6a304264c119b098e4deba52e` outside another Git tree.
Activate the pinned switch with `OPAM_SWITCH_PREFIX` set. Set `HERE`
to the absolute path of this history directory in a Git checkout
and `UPSTREAM` to the absolute checkout of
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
Use macOS with permission to read retired-instruction counters.
The experiment compiles and loads native checker code. The patches
apply only to the disposable extraction. The grouped replay omits
one discarded array reference from the measurement harness. The
[recheck](recheck.csv) validates its three source digests and sampled
comparisons.

```sh
ROOT="$HERE/../../../.."
git -C "$ROOT" archive cd40bac2 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$HERE/../2026_12_14_eval_jit_rules/integration.patch"
git apply "$HERE/../2026_12_14_eval_jit_schedules/woset.patch"
git apply "$HERE/observe.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe levels.exe
INPUT="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
RULES=2 TRIAL=trusted_jit POLICY=pair CUT=guard SINGLE=0 ./levels.exe check --jobs 1 --eval-mode native --max-steps 650000000 --include "$UPSTREAM" "$INPUT" 2>levels.log || test $? = 3
RULES=2 TRIAL=trusted_plan POLICY=pair CUT=guard SINGLE=0 ./levels.exe check --jobs 1 --eval-mode native --max-steps 650000000 --include "$UPSTREAM" "$INPUT" 2>plan.log || test $? = 3
RULES=2 TRIAL=trusted_plan POLICY=pair CUT=eighth SINGLE=0 ./levels.exe check --jobs 1 --eval-mode native --max-steps 650000000 --include "$UPSTREAM" "$INPUT" 2>plan_long.log || test $? = 3

git apply -R "$HERE/observe.patch"
git -C "$ROOT" archive 8831a88a agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/shared.patch"
git apply "$HERE/calibrate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe study.exe
ocamlopt -I +unix unix.cmxa counts.ml -o retired
./retired guard 1 verify_off,verify >verify.csv
./retired guard 3 off,shared >guard.csv
./retired eighth 2 off,shared >eighth.csv

git apply -R "$HERE/calibrate.patch"
git apply "$HERE/admit.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe priced.exe
ocamlopt -I +unix unix.cmxa counts.ml -o count_prices
./count_prices guard 1 verify_off,verify_priced,verify >conformance.csv
./count_prices guard 3 off,priced,late >prices.csv
./count_prices eighth 1 off,priced,late >long.csv
./count_prices eighth 1 late,priced,off >reverse.csv
ocamlopt -I +unix unix.cmxa measure.ml -o measure
LEVELS=priced ./measure ./priced.exe guard 1 reference,stale,broken,trusted_plan >fallback.csv

git apply "$HERE/isolate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe isolate.exe
ocamlopt -I +unix unix.cmxa counts.ml -o count_isolate
./count_isolate guard 1 hit_base,hit_fold,miss_fold,miss_base >isolate.csv
./count_isolate guard 1 miss_base,miss_fold,hit_fold,hit_base >isolate_reverse.csv
```

The `levels,` lines of the two short logs should match. Use one set
and the corresponding lines of `plan_long.log`, replacing the first
field with the marker name, to compare with `operands.csv`.
