# Field projection after case reuse

The [previous driver](../2026_12_16_path_observer/README.md)
already covers many case bodies. In [this experiment](driver.patch)
the second opening learns what can still be saved by starting at
the projection. The [decision](../../../decisions/2288_path_lifetime.md)
describes the runtime guards. Default evaluation and RuntimeJIT
are unchanged.

## Whole processes

Use the median of three single-worker processes on checker `89dea23a`
for each of `new_base` and `candidate`. The last two rows are one
pair on `d6624a1a` with [per-module budgets](../../../decisions/2284_per_module_step_budget.md).
Do not combine the two accounting schemes. The driver uses native
evaluation in all rows. Use only plain runs without diagnostic counters
or GC settings for performance comparisons.

| Simulation | Build | Retired instructions | Allocated bytes | Peak RSS in bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | new_base | 168,840,194,819 | 24,326,894,464 | 481,394,688 |
| 100M | candidate | 168,453,270,720 | 24,237,395,624 | 492,437,504 |
| 600M | new_base | 953,226,149,016 | 144,933,868,616 | 1,712,128,000 |
| 600M | candidate | 952,861,029,785 | 144,092,633,296 | 1,772,060,672 |
| 600M per module | head_base | 958,388,718,626 | 145,688,591,280 | 1,677,246,464 |
| 600M per module | head_candidate | 957,968,549,648 | 144,838,144,224 | 1,810,792,448 |

At 100M the changes were −0.2292% instructions, −0.3679%
allocation and +2.2939% peak RSS. At 600M they were −0.0383%,
−0.5804% and +3.5005%. The per-module pair changed by −0.0438%,
−0.5837% and +7.9622%. The instruction changes are small. The
largest gain is in cumulative allocation, with a repeatable peak
memory regression in the three long runs.

All Simulation runs stopped with status 3 at the resource limit.
The origin, solved count, meta count and pending count were
`11570 64596 69010 33` at 100M and `11452 64620 69010 0` at 600M.
Even with equal stop coordinates, the per-module checker covered
more openings. No Simulation run completed the module.

Three controls completed with status 0 on `89dea23a`. Their stdout
matched and the new rule never activated. Allocation increased by
120 bytes in each. These are medians of three plain runs.

| Root at 100M | Instructions | Peak RSS |
| --- | ---: | ---: |
| HITs/SmashProduct/Hexagon | +0.0461% | −0.0486% |
| HITs/Sn/Multiplication | −0.0895% | −0.0815% |
| Data/Nat/Root | +0.0209% | −0.1723% |

## How much stays live

The [first probe](retention.patch) on `73b17dc5` measured 52,330
openings. In `mp`, the sum of the minor allocation deltas was
1,674,317,962 words, about 13.4 GB. At most 35,251 words were
allocated during any one opening. This excludes the cost of the
entry and exit probes. There were 1,618 minor collections across
these intervals. Each exit cleared at most 26 occupied case slots.

In a separate process (`mc`) collect full GC statistics with the
result still needed by the caller, clear the entries and collect
again. Repeat once with an empty table. [23 samples](roots.csv)
include idle and vetoed parents, both in case training and later
openings. Raw decreases were 662–753 words outside case training
and 4,574–4,701 words in training. The empty repeat added 24 words
in every sample. Treat small differences as approximate.

The [second probe](projected.patch) on `d6624a1a` (`hm`) cleared
projection entries first. At 23 exits the decrease for projections
alone ranged from −24 words with empty slots to 532 words in the
second opening. All 13 exits with four projected values released
136 words apiece. Case slots then accounted for 662–4,701 words.
These measurements see only data reachable exclusively from the
tables at return. They cannot bound live data during the opening
or measure the lifetime of results shared with another consumer.

To isolate sensitivity to collection scheduling, rerun the previous
change on `73b17dc5` with exit statistics enabled. In the [GC runs](gc.csv)
the RSS difference between `old` and `base` fell from +85,786,624
bytes to +7,946,240 bytes when halving the minor heap to 524,288
words. The difference in maximum heap size fell from 10,904,530 to
792,409 words. Both comparisons used the same binaries. Smaller
minor heaps also increased instruction counts. Keep the runtime
defaults. Collection policy affects the peak, but the samples do
not establish a single cause.

## Where to start replay

On `73b17dc5` sample one in 127 openings starting at the second.
In 413 samples, [physical application repeats](terms.csv) with
identical environment values covered 11,868 outer ticks. Restricting
comparison to slots read by the body raised this to 13,152.
Structural comparison on bounded terms raised it to 47,161.
Avoid a structural term walk per lookup.

The [operation census](survey.csv) compares completed calls with
matching current inputs and demand depth in the same samples. The
counts below omit repeats inside another matching operation of the
same kind. Kinds can overlap. They are independent estimates.

| Boundary | Clean outer repeats | Ticks | Repeats costing at least five ticks |
| --- | ---: | ---: | ---: |
| Lambda body and arguments | 4,940 | 9,912 | 413 |
| Global application | 52,912 | 118,389 | 5,979 |
| Record field | 18,405 | 18,366 | 0 |
| Single application | 20,640 | 28,092 | 413 |
| Force | 77,657 | 0 | 0 |
| Collected arguments at a definition | 15,407 | 45,019 | 1,807 |

The [broad pilot](pilot.patch) on `89dea23a` intercepted projections,
direct calls and global calls. At 100M, admitting all positive charges
(`p1`) displaced every case hit. With zero charges also admitted, a
plain 600M run (`pa1`) used 969,822,456,336 instructions and
147,171,561,296 allocated bytes, both worse than `new_base`.
The [projection census](fields.csv) instead preserved the first
opening. At 600M one projection had 591,877 offers and no hits.
Another had 621,912 hits from 51,826 installations. The identifiers
are specific to this run. Selection uses no hardcoded identifiers.

## Count only additional work

| 600M census | Case hits | Case ticks | Projection hits | Projection ticks | Additional ticks |
| --- | ---: | ---: | ---: | ---: | ---: |
| new_base | 2,857,792 | 13,973,618 | 0 | 0 | 0 |
| candidate | 2,234,868 | 13,350,694 | 986,756 | 1,610,224 | 987,300 |
| head_base | 2,888,951 | 14,126,450 | 0 | 0 | 0 |
| head_candidate | 2,259,203 | 13,496,702 | 997,560 | 1,627,856 | 998,108 |

Compute the difference of the two combined tick totals within each
pair. A projection skips part of the previous case dispatch. It still
debits the entire original budget. Glue, family fusion and body reuse
counts from the earlier rules matched across each pair.

The [audit](audit.patch) restores the original fuel and depth bound
and runs the ordinary operation with both path rules disabled on
every hit. Check value, fuel, depth, peak, enclosing mark, block
bound, solution and meta counts, pending list, record-line count,
demand, observer flags and effect stamp. All 344,248 short and
3,221,624 long hits agreed on `89dea23a`. The updated checker agreed
on 380,237 and 3,256,763 hits respectively. This exercises replay
on these inputs. The [model](../../../../agda-oxide/jit/eval/path_calls.agda)
proves the split charge law for any budget and assumes the validity
of completed pure observations.

## Price the dispatch

The first seven alternatives below each have one plain long run.
Use them to compare mechanisms, with the same ownership and setup
as in the final driver. The last row shows the three-run median.

| 600M build | Instructions | Allocated bytes | Peak RSS in bytes |
| --- | ---: | ---: | ---: |
| field | 953,706,545,054 | 144,680,281,184 | 1,741,701,120 |
| narrow | 953,596,130,794 | 144,802,575,024 | 1,802,960,896 |
| mix | 953,023,426,676 | 144,601,899,832 | 1,597,800,448 |
| local | 953,325,085,102 | 144,272,903,272 | 1,816,526,848 |
| borrowed | 953,855,740,218 | 143,773,725,056 | 1,691,222,016 |
| early | 953,463,952,610 | 143,773,736,560 | 1,675,821,056 |
| guard | 952,986,232,619 | 144,089,597,424 | 1,724,465,152 |
| candidate | 952,861,029,785 | 144,092,633,296 | 1,772,060,672 |

`field` measured the ordinary allocation on misses even in the
plain build. Use that variant to identify opportunities. `narrow`
instead prices each hit by the argument list length and each
installation at three cons cells. `mix` also checks readiness
and folds the next four bits into the index of a 16-slot table.
Hits rose from 832,290 to 986,756, with 379,512 observations
against 2,075,066 installations in `field`. No production decision
reads GC counters.

Forcing callbacks onto the stack with a non-tail call (`local` for
cases or `borrowed` for both) lowered allocation but increased
long-run instructions. Moving selection before those callbacks
(`early`) cut detailed case dispatches from 8,527,920 to 3,152,932
and projection dispatches from 3,300,672 to 1,366,268 with identical
hits. Keep the early filters with ordinary callback placement
(`guard`). The final implementation shares replay and stores the
validated width in the entry, adding one word per installation.
The filters have compiler-checked zero allocation. The complete
operation can allocate.

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox, one worker and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Prepare `new_compact`
from the [previous recipe](../2026_12_16_path_observer/README.md#reproduce)
as `base` in a disposable `$TREE`. Use the final interface comment
from `0264f540`. Keep the checkout outside the tree. Set `$HERE`
to this directory in the checkout. Apply patches inside the tree
with `git apply --no-index -p1`. Take a fresh copy of the stated
parent for each variant.

* For `old` use the previous recipe's `new_base`. Add
  [retention.patch](retention.patch), [terms.patch](terms.patch)
  or [survey.patch](survey.patch) separately to `base` for `meter`,
  `trace` and `survey`.
* For `new_base` update the semantics sources from the checkout root.

```sh
git diff 73b17dc5 89dea23a -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

* Apply [pilot.patch](pilot.patch) to `new_base` for `pilot` and
  [field.patch](field.patch) to `pilot` for `field`. The three
  numeric flags in [runs.csv](runs.csv) are minimum ticks.
  A blank disables that observer.
* From `new_base` derive `local` with [local.patch](local.patch)
  or `narrow` with [narrow.patch](narrow.patch). Add [mix.patch](mix.patch)
  to `narrow` for `mix`. Add [borrowed.patch](borrowed.patch)
  or [guard.patch](guard.patch) separately to `mix` for `borrowed`
  and `guard`. Apply [early.patch](early.patch) to `guard` for `early`.
* For `candidate` start from `new_base`. For `audit` add
  [audit.patch](audit.patch) to `candidate`.

```sh
LIB=agda-oxide/jit/eval
for file in path_calls.ml path_calls.mli
do
  git show "07c78e98:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$HERE/driver.patch")
```

* For `head_base`, `head_candidate` and `head_audit` update `new_base`,
  `candidate` and `audit` respectively. For `head_meter` add
  [projected.patch](projected.patch) to `head_candidate`.

```sh
git diff 89dea23a d6624a1a -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Use the [release build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path` and each row's root, limit and flags. Leave
blanks unset. With `SEG=census` set `LEFT=count BOUNDS=count`.
Compare status, stdout, `end` and non-allocation `stats` fields within
a checker, root and limit. Read instructions and RSS from
`/usr/bin/time -lp` and allocated bytes from the last `stats` field.

* [events.csv](events.csv) takes `stats` offsets 0–4 after the mode,
  `fields` 6, `bodies` 1, `links` 3 and 7 and the `reuses` row.
  For `pilot` and `field` use [pilot.csv](pilot.csv) for the three
  eight-counter blocks of `pilot`, omitting empty blocks.
  [fields.csv](fields.csv) copies `field14` rows. Word estimates
  credit the saved observation on each hit.
* [windows.csv](windows.csv) copies `window`. Groups 0 and 1 mean
  idle case training and subsequent openings. Groups 2 and 3 mean
  the same under a veto. [roots.csv](roots.csv) copies `reach`,
  leaving projection fields empty for `meter`. Use the named
  exit statistics in [gc.csv](gc.csv).
* [terms.csv](terms.csv) uses `trees` offsets 0–24.
  [survey.csv](survey.csv) copies `survey`. Kinds 0–5 follow the
  operation census above. Offsets 3–5 after the sample count
  exclude visits under a repeat of that kind. Inclusive word
  estimates use `Gc.minor_words` and can include instrumentation.
  Use these probes only to locate candidates.
