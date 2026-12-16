# Measure peak depth per evaluation and reprice partial comparisons

The [previous profile](../2026_12_17_partial_spines/README.md)
left two costly intervals in Cubical Woset Simulation. The common
evaluator can already reuse a completed lambda inspection. Allow a
deeper caller at the same binder level during unique inference when
the existing depth guard fits. Measure independent depth peaks
separately. In the private EvalJIT driver, reprice successful partial
spine reads after that change and keep their inputs weakly.

## Ordinary checker

The [ordinary process samples](normal.csv) use the checker at
`53b5b09e` and `62a0296c`. For matched progress, both builds
add only [raw.patch](raw.patch). This records the first matching
projected argument in each read-only inspection. There are no
experimental EvalJIT hooks. The [140 markers](normal_inspections.csv)
agree on the inspection, origin, solved count, metas, pending work,
depth, retractions and rolling digest. All 1,080 observations in
the twelve runs agreed on the corresponding shared prefix.

Each row compares medians of three fresh processes per side,
including startup and imports. The module steps subtract remaining
fuel from the starting allowance. Allocation is cumulative. Use
`raw40`, `warm40`, `raw140`, `warm140` and their `_2`, `_3` runs.

| Inspection | Metric | Before | After | Change |
| ---: | --- | ---: | ---: | ---: |
| 40 | Module steps | 99,799,273 | 42,036,787 | −57.88% |
| 40 | Retired instructions | 205,684,701,646 | 106,656,269,321 | −48.15% |
| 40 | Allocated bytes | 31,538,889,104 | 13,353,067,680 | −57.66% |
| 40 | Peak RSS in bytes | 494,616,576 | 455,360,512 | −7.94% |
| 140 | Module steps | 581,658,771 | 181,621,696 | −68.78% |
| 140 | Retired instructions | 1,118,501,839,133 | 439,036,864,130 | −60.75% |
| 140 | Allocated bytes | 183,238,189,688 | 60,445,324,904 | −67.01% |
| 140 | Peak RSS in bytes | 1,724,088,320 | 1,598,472,192 | −7.29% |

## Private EvalJIT driver

This separate series uses the [previous driver](../2026_12_17_partial_spines/README.md#reproduce)
with its own inspection counter, evaluator snapshot and earlier
specializations. Its marker is inside path opening. Compare within
each series. The ordinary checker and this driver can reach different
terms at the same ordinal. The [runs](runs.csv) below have detailed
counters off. Use the medians of `bases1–3` and `finals1–3` for
40, `base1–3` and `final1–3` for 140.

| Inspection | Metric | Before | After | Change |
| ---: | --- | ---: | ---: | ---: |
| 40 | Module steps | 81,063,406 | 40,901,858 | −49.54% |
| 40 | Retired instructions | 150,620,250,678 | 94,831,431,187 | −37.04% |
| 40 | Allocated bytes | 20,624,402,784 | 11,202,939,968 | −45.68% |
| 40 | Peak RSS in bytes | 500,793,344 | 446,513,152 | −10.84% |
| 140 | Module steps | 388,268,800 | 161,296,229 | −58.46% |
| 140 | Retired instructions | 679,075,175,658 | 361,200,584,877 | −46.81% |
| 140 | Allocated bytes | 95,569,437,744 | 44,235,509,832 | −53.71% |
| 140 | Peak RSS in bytes | 1,669,906,432 | 1,553,154,048 | −6.99% |

A further [209-entry comparison](extended.csv) uses one counter
run per side. Module steps fell from 572,285,326 to 219,732,807
(−61.60%) and instructions from 966,165,921,563 to 461,377,622,183
(−52.25%). Peak RSS rose from 1,524,039,680 to 1,631,551,488 bytes.
The 140-entry RSS improvement does not persist at every stop.

## Why the second interval regressed at first

The trial `study140` logs conversions costing at least 8,192
steps that end after markers 90 and 130, up to 65,536 events.
It recorded 46,976. Within each interval, intersect the fuel ranges
with the interval and count their union. Reads entering an inspection
without a replay request covered 69,798,245 and 67,064,917 steps,
respectively. All recorded comparisons succeeded. Two conversions
of `apply` against a blocked value cost exactly 28,560,952 steps
each. Similar work and hashes alone cannot establish equal inputs.
In `sample140`, 993 costly lambda reads had equal body hashes but
only 146 had physically identical bodies. This probe records lambda
misses at or above 65,536 ticks in these intervals.

The [counter runs](inspections.csv) separate depth reuse from
the cost of the remaining partial comparisons. The first two
numeric columns count the gaps between inspection entries.

| Run | 90–91 | 130–131 | Through 140 |
| --- | ---: | ---: | ---: |
| `base140`, previous driver | 69,964,219 | 68,427,136 | 388,268,800 |
| `mark`, allow disqualified observer only | 57,842,484 | 61,985,043 | 356,342,902 |
| `deep`, allow deeper reads only | 27,773,261 | 100,715,658 | 308,491,214 |
| `prior`, both changes | 21,715,357 | 100,729,475 | 302,125,152 |
| `local`, also isolate the outer scope | 21,184,752 | 38,391,123 | 161,235,520 |
| `localoff`, isolated scope without partial reuse | 27,385,304 | 39,505,781 | 173,365,331 |
| `commononly`, isolated scope and previous partial policy | 22,353,526 | 38,679,706 | 163,418,900 |
| `final140`, isolated scope and revised partial policy | 21,149,850 | 38,276,461 | 161,067,437 |

In `prior` the [depth bound](bounds.csv) climbed from 286 at
inspection 1 to 14,969 at 90. At 91 it reached 19,744 and remained
there. A deeper read needs the recorded relative peak plus a
256-frame probe margin. At a 20,000-frame ceiling this left no
room. The bound included unrelated earlier translations.

`local` starts each independent record-line scope at the top of the
current block and merges the maximum on exit. The largest bound
sampled at the 140 markers was 5,207. `peak` starts a measurement
on each lambda miss. `dual` does both. All three used 161,235,520
steps. Their counter runs differed by less than 0.02% in instructions.
Use the single outer boundary to avoid repeated bookkeeping inside
the walk. The binder level, code, ordered environments, replay flag,
translated child bound and hard depth limit remain necessary.

## What remains for EvalJIT

A live nested observer still requires the ordinary path. A tainted
observer has already lost permission to publish evidence. The
private driver can reuse a completed read under that observer,
propagating the peak within the hard ceiling. Keep both ordered
argument checks and reject effects and requests for replay.

Use the [partial counters](partials.csv) with the common changes
active. All these trials allow tainted observers unless stated.
The strong-input trials count a graph probe per side. A probe costs
at most 512 steps. The totals include misses.

| Run | Threshold | Witnesses | Probe ticks | Hits | Module steps |
| --- | ---: | ---: | ---: | ---: | ---: |
| `small` | 32,768 | 5,845 | 400,310 | 72 | 162,771,312 |
| `local` | 65,536 | 4,238 | 252,752 | 75 | 161,235,520 |
| `medium` | 131,072 | 2,226 | 111,790 | 69 | 161,094,710 |
| `upper` | 196,608 | 1,599 | 84,193 | 69 | 161,067,437 |
| `large` | 262,144 | 444 | 26,466 | 8 | 170,610,140 |
| `passiveoff`, bypass tainted observers | 196,608 | 1,391 | 57,112 | 55 | 163,285,487 |
| `shorter`, two entries per bucket | 196,608 | 1,624 | 70,750 | 62 | 162,705,110 |

The new partial policy saves 12,297,894 steps (7.09%) relative to
disabling that table after the common changes, or 2,351,463 (1.44%)
relative to the previous partial policy on the new common evaluator.
Most of the improvement came from the common evaluator. These
comparisons keep the other EvalJIT specializations in the driver.

## Retention and replay

In the original private driver, [each table snapshot](heaps.csv)
uses `Obj.reachable_words` on the entry array just after insertion.
It excludes the owner record. The median was 480,062 words across
5,253 writes. The largest array with its reachable inputs occupied
48,415,769 words in interval 130–131. The [two selected snapshots](roots.csv)
use `Obj.uniquely_reachable_words` with two roots. One is the array.
The other groups the checker state, the inspection's lambda table
and both current spines. At the second peak, 15,626,263 words were
exclusive to the array relative to that group. Other references may
keep some of the same nodes alive. These are graph sizes, not
incremental RSS estimates. Heap walks themselves are costly.
Exclude those processes from performance comparisons.

After the scope and threshold changes, strong inputs still reached
46,029,070 words at one insertion. Use weak references for **both**
argument lists. Collection of either list forces an ordinary miss.
Before changing the common evaluator, weak keys alone increased work
by 3,674,214 steps (`weak140`, `weak2`). After the changes, the two
`soft` runs at 196,608 and the `final140` census retained all 69
hits of the equivalent strong table. Detailed counters shift garbage
collection. The three ordinary runs used 228,792 more steps than
the census. The final audit saw 68 hits. The difference illustrates
why a missing weak key must be a safe miss.

With `ORACLE17=on`, the strong version replayed all 69 hits in
`upperaudit`. The weak version replayed all 68 hits in `finalaudit`.
The earlier tainted-observer trial replayed 2,336 in `markaudit`.
Every replay succeeded with no request for solving, preserved the
checked state and respected the propagated bound. Use the
[previous audit contract](../2026_12_17_partial_spines/README.md#check-the-guarded-driver).
The 6,699 markers in 44 private digest runs agree on ordinal, origin,
solved count, retractions, depth, body hash and rolling digest for
the corresponding prefix. Hashes check alignment only. Neither these
observations nor the Agda arithmetic model prove refinement of the
driver. All experiments use TrustedEval.

## Beyond the matched prefix

Without the inspection stop, all Simulation runs at 600 million
steps exhausted the budget (status 3). They reached different work.
In the ordinary checker, peak RSS increased from 1,663,090,688 to
2,007,957,504 bytes. Instructions increased from 1,151,139,053,172
to 1,718,179,176,739.

In the private driver, the previous run reached inspection 209.
The new one reached 406, then continued past the last selected
opening. The solved count increased from 64,620 at entry 406 to
64,634 at exhaustion. The [last two runs](tail.csv) share all 406
markers. Fuel and work can vary with collection.

| Run | Last marker | Retired instructions | Allocated bytes | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| `base600` | 209 | 1,043,515,759,084 | 148,545,278,048 | 1,569,243,136 |
| `final406`, stop at entry | 406 | 1,098,945,207,967 | 133,988,952,056 | 1,988,788,224 |
| `final600`, continue to exhaustion | 406 | 5,464,191,233,968 | 434,318,356,184 | 10,105,176,064 |

The two new processes differ by 4,365,246,026,001 instructions,
about 80% of the longer run's total. At inspection 406 the remaining
fuel differed by 458,327 ticks. This subtraction estimates the cost
of the suffix. It is not a direct measurement of a single operation.
A two-second macOS `sample` snapshot during `final600`, at a four
millisecond interval, showed GC marking, hashing in `quote_shared`
and quotation table probes. The sample has no inspection timestamps.
Measure those operations after entry 406 before attributing the
suffix to them.

## Completed controls

All controls completed at 100 million steps with byte-identical output.
Use three ordinary runs per side, including setup and imports. The
private census runs ending in `0` saw zero partial offers.

| Cubical root | Ordinary instructions | Ordinary peak RSS | Private instructions | Private peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Data/Nat/Root | +0.2563% | +0.2629% | −0.0152% | −0.1438% |
| HITs/Sn/Multiplication | +0.1130% | +0.3253% | +0.0294% | +0.2345% |
| HITs/SmashProduct/Hexagon | −0.0259% | −0.2196% | +0.0185% | +1.6847% |

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Set `UPSTREAM` to
that library root and `HERE` to this history directory. Copy the
sources to private trees. For a relative tree in the checkout,
apply each patch from the root using
`git apply --no-index -p1 --directory="$TREE" "$HERE/name.patch"`.
Build inside each tree.

```sh
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
```

Use `Cubical/Relation/Binary/Order/Woset/Simulation.agda` for
`sim`. For `nat`, `sn`, `hex`, use the three controls in order
under `Cubical/` with the `.agda` extension. Each process uses the
following command with `STEPS` equal to `limit_m` times one million.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps "$STEPS" --include "$UPSTREAM" \
  "$UPSTREAM/$FILE"
```

### Ordinary builds

* Use `53b5b09e` for `stock`, `62a0296c` for `scoped`. For
  `common`, replace only `agda-oxide/semantics/core/unify/unify_spines.ml`
  in `stock` with its version from `62a0296c`.
* Apply [raw.patch](raw.patch) to `stock` for `raw` or to `scoped`
  for `warm`. Set `OPS18` as recorded in [normal.csv](normal.csv)
  only for these two probes. They stop deliberately by raising
  step exhaustion (status 3). Require the last `stock18` ordinal
  to equal the requested stop. Use its remaining fields in order,
  followed by the process instruction count, `alloc18` from
  `Gc.allocated_bytes`, maximum RSS and `cksum` on stdout. Allocation
  is unavailable on the uninstrumented builds.

### Private builds

Reconstruct `four` in the
[previous recipe](../2026_12_17_partial_spines/README.md#reproduce)
as `base`. Unless specified, start a fresh copy of `base` for each
build. The previous invocation, settings for `SEG`, `LEFT`, `BOUNDS`
and `DROP`, marker format and status 79 for deliberate inspection
stops still apply. Set the space-separated environment assignments in
`settings` of [runs.csv](runs.csv), leaving other trial flags unset.
Use the same extraction as the previous [events](events.csv) and
[partial observations](partials.csv). Restrict diagnostic drivers
to the listed values and one worker.

* [study.patch](study.patch) logs `read18` rows for `study`.
  The owner, initial fuel, ticks, depth and binder level precede
  the starting and ending modes (2 for independent inspection),
  flags, inspection ID, success and two input tags.
  [sample.patch](sample.patch) adds `lambda18` for `sample`.
  Compare fields 4 and 5 after the tag for equal hashes and field 8
  for body identity.
* [memory.patch](memory.patch) builds `memory`. [roots.patch](roots.patch)
  builds `roots`. For [heaps.csv](heaps.csv) group `heap18` rows
  by remaining fuel relative to the two inspection intervals, or
  take all. Use nearest-rank quantiles on the word counts.
  [roots.csv](roots.csv) takes `roots18` fields in order.
  [weak.patch](weak.patch) builds the original `weak` variant.
* [guards.patch](guards.patch) builds `guards`. `DEEP18` extends
  lambda reuse, `MARK18` enables the disqualified-observer trial.
  [price.patch](price.patch) builds `price` with both changes in
  unique inference. `PART18=off` bypasses the partial table.
  `LOG18=on` logs stores and hits as `price18` with slot −1 for
  a store. `MIN18` defaults to 65,536 and `WAYS18` to four.
* From `price`, apply [bounds.patch](bounds.patch) for `bounds`.
  `SCOPE18` isolates the outer scope and `PEAK18` the individual
  lambda. The four `limit18` series give [bounds.csv](bounds.csv).
  From `bounds`, apply [cost.patch](cost.patch) for `cost`.
  `PASS18` enables reuse under a disqualified observer and
  `HEAP18` records graph sizes for the strong table.
  From `cost`, apply [soft.patch](soft.patch) for `soft`.
* For `final`, run the following at the checkout root on a fresh
  copy of `base`. [final.patch](final.patch) carries the two common
  changes into the previous private evaluator and updates its observer.

```sh
LIB=agda-oxide/jit/eval
for file in partial_spines.ml partial_spines.mli
do
  git show "a228ca1d:$LIB/$file" > "$TREE/$LIB/$file"
done
git apply --no-index -p1 --directory="$TREE" "$HERE/final.patch"
```
