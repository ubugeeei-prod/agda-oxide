# A second EvalJIT publication on Woset

[Decision 1311](../../../decisions/1311_eval_jit_follow_up.md) ·
[Demand interface](../../../../agda-oxide/semantics/jit/eval/demand.mli) ·
[First publication](../2026_12_14_eval_jit_demand/README.md)

A second publication reduced allocation by **274,936,864 bytes** and
minor collections by **32** in both orders. The total instruction
change reversed sign. Keep the extra observation optional. These are
private TrustedEval runs on two prefixes of Woset Simulation. Every
process deliberately stops at a resource limit with exit status 3.

## Reprice the eight remaining bodies

Use the same pinned source, 16 plans, 218-operation budget, leaf and
level choices and first-stage prices as the previous trial. Reuse the
first-stage policy exactly. On the long prefix, the eighth review at
4,194,304 successful guards selects 4620, 363, 377, 4439, 50, 1020,
4440 and 4473. These use 45 operations. Freeze this set for calibration
and check the recording, order and generated digests across the
calibration, timing and validation runs.

The [calibration build](conditional.patch) makes all sixteen functions
available privately. The outer evaluation interprets the plans.
Probe the first valid call to each remaining body and the first after
dispatch 524,288 on the short prefix. Both precede the first promotion.
Check ordinary, plan and native agreement on copies. Check a mixed
evaluation and count all already selected invocations nested below the
parent, including transitive calls. During each timed pair both versions
run those children natively and the other children as plans. Only the
outer body changes. This controls for child savings and tests a specific
first batch. Prices may change for different inputs or a different batch.

Each of [three processes](check.csv) runs four alternating pairs per
phase, with a warm call before the loop and equal start fuel, loop
steps, final fuel and depth. The [384 intervals](conditional.csv) give
process, body, phase, cold steps, nested native calls, pair, mode,
repetitions, instructions, allocated bytes and loop steps. Take the lower
of the two phase medians of the twelve paired integer savings per call.
See [revised prices](revised.csv) and the [old prices](../2026_12_14_eval_jit_demand/prices.csv).
The previous measurements sent all nested calls through reference
evaluation. Input diversity and counter noise limit causal attribution.

| Body | Native calls below it | Earlier price | Conditional price | Bytes saved per call |
| ---: | ---: | ---: | ---: | ---: |
| 4426 | 91 | 18,082 | 16,302 | 1,064 |
| 481 | 2 | 2,491 | 2,495 | 320 |
| 1544 | 1 | 4,723 | 4,709 | 464 |
| 484 | 0 | 1,446 | 1,446 | 184 |
| 1543 | 0 | 3,671 | 3,671 | 376 |
| 4368 | 5 | 788 | 778 | 120 |
| 4367 | 4 | 1,010 | 1,002 | 160 |
| 4451 | 38 | 2,752 | 2,728 | 240 |

Reuse the marginal setup prices and empty compiler plus emission cost
of 546,539,474 instructions from the [generation samples](../2026_12_14_eval_jit_demand/generation.csv).
Add 2,081,078, the median cost of the second private load in each
process. The new common fee is **548,620,552**. The selected five bodies
add 1,051,885,982 in estimated setup, making 1,600,506,534 in all.
The compiler alone actually used 1,471,750,194 to 1,555,272,841 on
the additional five in the timed runs.

## Observe only residual hits

After the first successful load, compact the remaining eight plans
into fresh counters. Start at two windows of 16,384 residual hits.
Double after deferral up to 8,388,608 per window. At each review take
the minimum per slot across the two halves and project it over one,
two or four future windows. Bound the horizon by both the window limit
and fuel minus the triggering tick. The horizon is a sensitivity test,
chosen externally. No future counts enter the online decision.

| Future windows | Decision at total hits | Residual hits seen | Forecast hits | Actual residual hits left | Predicted net (M instructions) | Net using actual counts (M) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 12,954,115 | 1,048,576 | 519,324 | 920,698 | 0 | 0 |
| 2 | 12,954,115 | 1,048,576 | 1,038,648 | 920,698 | 238.74 | 36.04 |
| 4 | 8,567,241 | 524,288 | 1,048,184 | 1,444,986 | 265.44 | 960.09 |

With one window, the last completed review declines and the next
window never fills. With two or four, the second batch is 4426, 481,
484, 4368 and 4367. It adds 105 operations and 5,826 source bytes.
The combined table holds 13 bodies of width 150. Both choices agree
with the best subset for the remaining calls under the same prices.
The two-window policy overestimates future visits. The four-window
policy starts earlier, with more opportunity to recover costs and
greater exposure if the check stops early.

The [offline replay](inspect.patch) subtracts successive counts in
the [validation census](census.csv) to compute [these forecasts](forecast.csv).
Census columns are the variant, total hits and the eight body counts in
the order of the price table above. The failed second load leaves the
first table active and supplies one extra snapshot. Counts agree at the
shared boundaries. Net under actual counts still uses calibrated prices.
It excludes observation and any change in collection behavior. The
four-window estimate of 960 million is only about 0.095% of total
instructions. Expected gross allocation savings of 275,102,440 bytes
come within 165,576 bytes of the process-level reduction.

## Compare fresh processes in both orders

Use one checker worker on macOS arm64. Each [timed process](rounds.patch)
uses the same two-request worker and private staging table. Live code
changes at guarded entries after a successful append. The triggering
activation keeps its original plan. The first compiler invocation
produces the same 4,047-byte source as before. The second emits only
the five new bodies. Count checker plus compiler instructions from
`/usr/bin/time -lp` as in the previous trial. Emission, loading and
publication already occur inside the checker. Allocations are checker
bytes at the last marker. Calibration runs are separate. Each timed
process reads its own input price tables.

| Prefix | Trial | Policy | Total instructions | Allocated bytes | Minor collections |
| --- | --- | --- | ---: | ---: | ---: |
| Short | 1 | Once | 88,218,338,238 | 12,430,189,432 | 1,483 |
| Short | 1 | Four windows | 88,150,979,175 | 12,430,194,408 | 1,483 |
| Long | 1 | Once | 1,011,362,906,183 | 171,514,891,328 | 20,411 |
| Long | 1 | Four windows | 1,009,646,157,905 | 171,239,954,464 | 20,379 |
| Long | 2 | Four windows | 1,004,585,927,388 | 171,239,954,464 | 20,379 |
| Long | 2 | Once | 993,081,393,728 | 171,514,891,328 | 20,411 |
| Long | Single | Two windows | 1,015,421,779,011 | 171,339,496,056 | 20,390 |
| Long | Single | One window | 1,011,424,840,428 | 171,514,903,016 | 20,411 |

The [short runs](short.csv) finish six reviews without generation.
The [paired long runs](paired.csv) show −0.17% then +1.16% for four
windows against one publication. Variation between the two controls
exceeds the modeled gain. The [other horizons](horizons.csv) each have
one sample. The one-window policy costs 11,688 extra bytes in total.
Independent jobs ran on this machine during measurement. No stable
instruction improvement follows from these samples.

The [counter loop](overhead.csv) runs 4,194,304 visits, either alone
or with setup and eight reviews. For the follow-up, prepare a parent
that has already selected slot zero outside the interval. Include
compaction in the complete measurement. With 16 priced slots, moving
from 16 to 512 initial candidates leaves 15 dense slots either way.
The complete follow-up allocates 12,392 and 16,360 bytes respectively.
With all 512 priced it allocates 393,320 bytes. Every hits-only loop
reports 80 bytes of meter overhead. The initial and residual loops
use different index arithmetic. Compare scaling within each loop.

## Check the publication boundary

The [validation build](validate.patch) compares ordinary, interpreted
and generated results on copied evaluator state. It exercises zero
and short fuel, depth exhaustion and a shallow guard miss. All 13
installed slots were checked in 15,391 comparisons. With an absent
compiler on the second request, 14,199 comparisons passed. The
[driver](validation.csv) requires a rejection and fresh use of all
eight earlier slots after failure. It also checks both generated
source digests. No half-built table becomes live.

All runs stop at the same markers for their prefix. The short prefix
uses 43,265,742 steps and has 1,420,215 hits. The long one uses
523,636,858 steps with 20,637,792 hits and matches all eight retries.
Both have 19 misses. The comparisons are samples. This experiment
does not establish refinement of the generated functions or successful
checking of the entire module.

## Reproduce

Start in an empty directory outside any Git tree with the pinned
OxCaml 5.4.0+ox switch and `OPAM_SWITCH_PREFIX` active. Use macOS
with instruction counters available. Set `ROUNDS` to this history
directory's absolute path in the checkout and `UPSTREAM` to
[Cubical f92da774](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
These experiments compile and load native code only in the private
checker. Replay the saved calibration values for the published choices.

```sh
HERE="$ROUNDS/../2026_12_14_eval_jit_demand"
git -C "$HERE/../../../.." archive 0ae0b77afd95fcf6a304264c119b098e4deba52e | tar -xf -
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
git -C "$ROOT" archive 85a123cb agda-oxide/semantics/jit/eval | tar -xf -
git apply "$HERE/online.patch"
cp "$HERE/prices.csv" prices.csv
git apply "$HERE/recheck.patch"
git apply "$ROUNDS/conditional.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe conditional.exe
ocamlopt -I +unix unix.cmxa counts.ml -o price
./price guard 3 all >check.csv 2>conditional.csv
ocamlopt reprice.ml -o reprice
./reprice "$HERE/generation.csv" >fresh.csv

git apply -R "$ROUNDS/conditional.patch"
git -C "$ROOT" archive e1f1064306374ee0b205e80cac05bced7b6e77bc agda-oxide/semantics/jit/eval | tar -xf -
git apply "$ROUNDS/rounds.patch"
cp "$ROUNDS/revised.csv" revised.csv
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe rounds.exe
ocamlopt -I +unix unix.cmxa counts.ml -o retire
./retire eighth 2 live,steady >paired.csv
./retire eighth 1 pair,again >horizons.csv
./retire guard 1 live,steady >short.csv

git apply "$ROUNDS/validate.patch"
dune build --root . --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe verified.exe
ocamlopt -I +unix unix.cmxa counts.ml -o verify
./verify eighth 1 fail2,audit >validation.csv 2>census.csv
git apply "$HERE/inspect.patch"
git apply "$ROUNDS/inspect.patch"
dune build --root . --profile release inspection/replay.exe inspection/overhead.exe
_build/default/inspection/replay.exe >forecast.csv
_build/default/inspection/overhead.exe >overhead.csv
```
