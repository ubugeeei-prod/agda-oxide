# EvalJIT demand observed on Woset

[Decision 1304](../../../decisions/1304_eval_jit_demand.md) ·
[Demand interface](../../../../agda-oxide/semantics/jit/eval/demand.mli) ·
[Previous batch measurements](../2026_12_14_eval_jit_batch/README.md)

**Question.** Can the checker avoid compiling on a short check and
choose a profitable subset on a longer one without knowing the cutoff?
Use one policy, one set of prices and the same sixteen prepared plans
for both prefixes. The driver switches tiers once on the long prefix
and stays on the plan interpreter throughout the short one.

## Calibrate the other thirteen bodies

Keep the pinned Woset recording, two specialized leaves, four maximum
guards and successor sharing of the previous experiment. Fix the old
leaf and level choices throughout to isolate whole-body admission.
The earlier three-body trial priced 50, 4620 and 4439. Remeasure
these alongside the other thirteen. Use three fresh processes and
one checker worker each on macOS arm64. See [calibration](calibrate.patch),
[compiler counts](generation.csv), [loop totals](calls.csv) and the
[resulting prices](prices.csv). Measurements use the previous
checker-only instruction meter.

1. For each recording, compile an empty publication and each singleton
   in forward, reverse and forward order across the three processes.
   Load privately while evaluation is suspended. Only body 4620 needs
   the shared leaf table. Compile all sixteen together last. Verify its
   source digest and run only this complete table on live entries.
2. On the first guarded visit for each body, and the first after
   dispatch counter 524,288, compare ordinary evaluation, the plan
   interpreter and native code using copies of the evaluator state.
   During the measurement loops run nested dispatch through the same
   reference evaluator on both sides. This limits double counting of
   child savings. It cannot price interactions with promoted children.
3. Run four alternating plan/native pairs per phase and process. Each
   interval repeats a warmed guarded call between 4 and 32,768 times
   with the count scaled to the cold fuel delta. A pilot showed that
   warm repeated calls need not spend the cold number of steps. Compare
   warm results, depth, total loop fuel and final fuel at equal inputs.
   Record cold steps and actual loop totals separately. All 768 retained
   intervals belong to matching pairs.
4. Take the median of the twelve paired integer savings per call in
   each phase. Use the lower of the two medians. Prices are local to
   this source, compiler and recording. Two inputs per body cannot
   cover all later environments. The initial and later inputs both
   occur before the successful promotion.

| Body | Ops | Early saving | Later saving | Saved bytes per call | Marginal setup (M instructions) | Chosen |
| ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 4426 | 68 | 21,275 | 18,082 | 1,064 | 557.08 | |
| 4620 | 11 | 2,250 | 2,246 | 456 | 306.19 | yes |
| 363 | 6 | 1,030 | 1,030 | 160 | 35.23 | yes |
| 377 | 6 | 817 | 818 | 120 | 23.94 | yes |
| 4439 | 3 | 523 | 523 | 96 | 18.77 | yes |
| 50 | 5 | 788 | 788 | 112 | 143.23 | yes |
| 1020 | 6 | 990 | 992 | 160 | 53.93 | yes |
| 481 | 16 | 2,492 | 2,491 | 320 | 143.34 | |
| 4440 | 3 | 502 | 501 | 96 | 43.13 | yes |
| 1544 | 29 | 4,756 | 4,723 | 464 | 357.23 | |
| 4473 | 5 | 891 | 891 | 152 | 42.05 | yes |
| 484 | 9 | 1,447 | 1,446 | 184 | 154.88 | |
| 1543 | 23 | 3,681 | 3,671 | 376 | 294.02 | |
| 4368 | 6 | 867 | 788 | 120 | 56.29 | |
| 4367 | 6 | 1,015 | 1,010 | 160 | 140.29 | |
| 4451 | 16 | 3,031 | 2,752 | 240 | 319.06 | |

The empty build (body 0) costs 546,539,474 instructions for source
emission and the compiler, taking the median of their sum. Only
the first load in a fresh process pays the full initial loader fee.
Add the median first load of 20,867,038 once to give a common cost
of 567,406,512. Subtract the empty emission and compiler cost from
each singleton median, floored at zero. Warm loader counts are
diagnostics. At sixteen bodies the sum of the prices is 3,256,086,624,
18.55% above the joint build (body −1) plus the same fresh load
allowance of 2,746,597,363. The model assumes independent marginal
costs. The compiler does not have to be additive.

## When does the checker switch?

Use [the online driver](online.patch) with 16,384 entries per first
half, maximum width 8,388,608 and a 218-operation budget. Keep
the solution, arity, definition, visibility and depth guards for
each plan. Count successful guarded entries only. Every entry costs
at least one evaluator tick. Bound the projection by the fuel left
after reserving the current tick. An entry miss has the same fallback
cost in both tiers. No cutoff, clock or future marker enters the
decision.

The [short prefix](short.csv) stops at 43,265,742 evaluator steps,
after 1,420,215 successful entries and 19 misses. Six reviews decline.
The [long prefix](long.csv) reaches 523,636,858 steps, 20,637,792
hits and 19 misses. Review eight at 4,194,304 successful entries
chooses eight bodies totaling 45 operations, with 411,945,023 steps
of fuel left. Their source is 4,047 bytes, against 15,460 for all
sixteen. Finish the triggering activation on its plan. Install compact
indices for subsequent calls. Remove counters after that one attempt.

### Check the prediction against subsequent visits

A separate [census](census.patch) uses an unaffordable fixed fee
to keep interpreting. It records [per-slot prefix counts](census.csv)
at each half, decision and following window end. Its
[checker run](census_run.csv) reaches the same markers. Use the
[offline replay](inspect.patch) to price each option from past counts
and then score its chosen set on the following window. At width
`w`, compare the first `w` and next `w` entries. The unseen test
interval covers entries `2w + 1` through `3w`. See [all nine
comparisons](forecast.csv) and [the winning review](promotion.csv).
The census uses the same workload and recording as calibration.

| Predictor at width 2,097,152 | Sum of absolute errors | Error / window | Overpredicted entries | Chosen | Predicted surplus |
| --- | ---: | ---: | ---: | ---: | ---: |
| Smaller count per slot | 6,529 | 0.311% | 2,029 | 8 | 474,295,245 |
| Recent half only | 4,298 | 0.205% | 2,149 | 8 | 476,269,623 |
| Original 1,696-entry proportions | 213,216 | 10.167% | 106,604 | 8 | 514,884,789 |

The smaller count costs some accuracy here and reduces the sum of
positive errors. It also gives zero to a site absent in either half.
All three predictors select the same eight bodies at this review.
Against actual following counts this set maximizes the modeled
surplus at 475,566,310 instructions, including a setup estimate of
1,233,883,898. These are modeled savings at measured visit counts.
They do not establish an instruction saving of that size. Body 4426
saves the most per entry but its 12,611 following visits would fall
329 million instructions short of its marginal cost.

At the next hypothetical review, the smaller counts select nine
bodies with modeled next surplus 2.234 billion against a retrospective
optimum of 2.236 billion. The original proportions select eleven and
yield 2.105 billion. This replay prices a single publication at each
decision independently. A second publication would need a new fee,
new marginal prices and a plan for already installed bodies.

## Count the overhead and the entire prefix

Measure retired instructions and allocated bytes. No timing threshold
is used. The baseline `0` interprets all sixteen prepared plans.
`live` starts on the same plans and observes demand. `all` immediately
compiles all sixteen. All three include recording, lowering, the same
plan guards and the original leaf policy. `live` also reads the price
table. These comparisons isolate the decision to compile plans. They
do not compare against the ordinary checker without an observer.

Add the compiler child to the checker count once. Emission and loading
are already part of the checker. The child count does not separately
measure assembler or linker descendants. The `execution` column starts
after installing the initial plans and ends at the requested marker.
Immediate compilation happens before that interval. For delayed code
the parent publication interval lies inside it, so subtract
`publication` when comparing execution without compilation. For
`live` this still includes observation and selection.

Each cell below gives **billions of instructions including generation**.
The paired rows use the same binary in opposite orders. The last row
of each prefix repeats the controls after requesting inlining of the
counter update. See [final short](recheck_guard.csv) and
[final long](recheck_long.csv) counts.

| Prefix and order | Plans only | Observed | All sixteen | Observed vs plans | Observed vs all |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short, plans first | 88.087 | 88.208 | 89.405 | +0.14% | −1.34% |
| Short, all first | 88.059 | 88.117 | 89.288 | +0.07% | −1.31% |
| Short, final, plans first | 88.182 | 88.166 | 89.336 | −0.02% | −1.31% |
| Long, plans first | 1,002.661 | 990.440 | 984.151 | −1.22% | +0.64% |
| Long, all first | 1,011.424 | 992.633 | 984.238 | −1.86% | +0.85% |
| Long, final, observed first | 1,020.889 | 997.200 | 1,010.116 | −2.32% | −1.28% |

On the short prefix the observer adds 15,832 allocated bytes over
plans only. It avoids the compiler in all three runs. On the long
prefix it saves 2,300,727,776 allocated bytes at the marker in each
comparison. It allocates about 1.19 GB more than compiling all sixteen.
The two long paired controls favor immediate compilation of everything.
The final run reverses that ordering. The all-native control itself
moves by about 26 billion instructions between builds, far more than
the saving from inlining a counter. No stable long-run advantage
over compiling everything is established.

### Per-hit work

The [isolated loop](inspect.patch) counts 4,194,304 entries at equal
slot distributions for each implementation. The `hits` case starts
after making the tracker and finishes before the first review.
The `complete` case includes tracker creation, eight deferrals and
pricing at the boundaries. Prepared prices are inputs. The fee is
deliberately unreachable. Compare [plain](plain.csv) and [inlined](inline.csv)
loops. Counts include the loop and meter reads.

| Candidates | Priced | Plain instructions per hit | Inlined instructions per hit | Inlined with reviews | Complete allocation in bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 16 | 53.01 | 43.01 | 43.05 | 12,288 |
| 512 | 16 | 53.01 | 43.01 | 43.24 | 51,968 |
| 512 | 512 | 53.02 | 43.05 | 43.49 | 369,408 |

All hit-only loops report the same 80 bytes for measurement.
The public `[@@zero_alloc]` contract checks the counter update.
The number of candidates affects retained counters and review cost.
It does not add a search to a hit. Decisions are bounded even for a
batch that never pays.

## Correctness and failure paths

The [validation run](validation.csv) covers three cases in fresh
processes. An audit verifies the initial target and sampled native
activations on copied states against the plan and ordinary evaluator.
It compares 14,199 entries, covers all eight installed slots, and
checks two step limits, depth exhaustion and a rejected depth guard.
Diagnostic visits are excluded from demand. A forced missing compiler
tests failure with the exact same attempted set. The worker removes
observation, installs no native entries and reaches the same long
marker on the plans. A third run uses an unaffordable fee and stops
after ten decisions without generating code.

An early integration attempt discarded the shared leaf table when
there was no initial native batch. The eventual compiler rejected
the unbound table. Keeping the prepared table through the decision
and emitting it only when body 4620 wins fixes that failure. The
[final driver](recheck.patch) checks the resulting source digest.

All measured runs require the expected resource diagnostic and exit
status 3 at a deliberate prefix cutoff. The driver checks the marker
sequence, fuel, source origin, solved and pending counts, hits and
misses. The long runs also require the same eight retry states and
selection counts. These are executable checks on a bounded prefix
using a private TrustedEval configuration. They establish neither
whole-module success nor CertificateEval.

The [Agda model](../../../../agda-oxide/semantics/jit/eval/demand.agda)
proves the whole-window minimum and aggregation bounds. The
[implementation tests](../../../../agda-oxide/semantics/jit/eval/demand_test.ml)
replay all 6,561 streams of eight hits on two priced slots and one
unpriced slot, and cover retained state, rounding and numeric limits.

## Reproduce

Work in a disposable extraction of
`0ae0b77afd95fcf6a304264c119b098e4deba52e` outside another Git tree.
Use OxCaml 5.4.0+ox in release mode with the pinned switch active,
`OPAM_SWITCH_PREFIX` set and macOS instruction counters available.
Set `HERE` to the absolute path of this history directory in the
project checkout and `UPSTREAM` to the checkout of
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The private experiment compiles and loads native code. Its flags and
measurements are local to this replay.

```sh
ROOT="$HERE/../../../.."
BATCH="$HERE/../2026_12_14_eval_jit_batch"
PREVIOUS="$HERE/../2026_12_14_eval_jit_reuse"
git -C "$ROOT" archive 49b05018 agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/../2026_12_14_eval_jit_paths/trial.patch"
git apply "$HERE/../2026_12_14_eval_jit_rules/integration.patch"
git apply "$HERE/../2026_12_14_eval_jit_schedules/woset.patch"
git apply "$PREVIOUS/shared.patch"
git apply "$PREVIOUS/admit.patch"
git apply "$HERE/../2026_12_14_eval_jit_successor/trial.patch"
git apply "$BATCH/meter.patch"
git -C "$ROOT" archive 3eb59d4a agda-oxide/semantics/jit/eval | tar -xf -
git apply "$BATCH/prices.patch"
git apply "$BATCH/controls.patch"
git apply "$HERE/calibrate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe measured.exe
ocamlopt -I +unix unix.cmxa counts.ml -o calibrate
./calibrate >generation.csv 2>calls.csv
ocamlopt prices.ml -o prices
./prices >fresh.csv

git apply -R "$HERE/calibrate.patch"
git -C "$ROOT" archive 85a123cb agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/plain.patch"
git apply "$HERE/online.patch"
cp "$HERE/prices.csv" prices.csv
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe live.exe
ocamlopt -I +unix unix.cmxa counts.ml -o retire
./retire guard 2 0,live,all >short.csv
./retire eighth 2 0,live,all >long.csv
./retire eighth 1 audit,fail,watch >validation.csv

git apply "$HERE/census.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe census.exe
ocamlopt -I +unix unix.cmxa counts.ml -o snapshot
./snapshot eighth 1 watch >census_run.csv 2>census.csv
git apply "$HERE/inspect.patch"
dune build --root . --profile release inspection/replay.exe inspection/overhead.exe
_build/default/inspection/replay.exe >forecast.csv 2>promotion.csv
_build/default/inspection/overhead.exe >plain.csv

git apply -R "$HERE/census.patch"
git apply -R "$HERE/plain.patch"
git apply "$HERE/recheck.patch"
dune build --root . --profile release inspection/overhead.exe agda-oxide/bin/agx.exe
_build/default/inspection/overhead.exe >inline.csv
cp _build/default/agda-oxide/bin/agx.exe inlined.exe
ocamlopt -I +unix unix.cmxa counts.ml -o recheck
./recheck guard 1 0,live,all >recheck_guard.csv
./recheck eighth 1 live,0,all >recheck_long.csv
```

Keep the archived prices for conformance. A new calibration can move
the decision boundary. The driver deliberately checks the winning
indices and the entry at which they were selected. The final driver
also checks the eight-body source digest.
