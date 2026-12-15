# Conversion between two Woset assignments

One pending equation accounts for **91.66%** of this interval.
Its most expensive child compares two applications of
`≺×→≡→isWeaklyExtensional`. All 32 outer inspections succeeded
without asking the solver to walk their arguments again. The
dominant repetition is within conversion. A [later revision](#follow-up-on-stuck-applications)
also spends 490,054 steps testing stuck spines inside those reads.

These diagnostics follow [reopened variables](../2026_12_15_reopened_variables/README.md).
The production evaluator and both JITs are unchanged. The cutoff
interrupts checking at a particular installation. Neither the cutoff
nor exhaustion of the ordinary 100M budget establishes success.

## Locate the comparison

Use Cubical [Woset Simulation, lines 277–304](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Relation/Binary/Order/Woset/Simulation.agda#L277-L304).
The `_↓_` definition constructs an initial segment. Count from just
after installing the first solution to just after installing the next.
Both points have origin 11459 and 32 postponed entries in the store.

| Revision | Solutions | Installed metas | Meta count | Cumulative steps at start | At stop |
| --- | --- | --- | ---: | ---: | ---: |
| `fb832f99` | 64495 → 64496 | 68857 → 68893 | 68925 | 73,436,715 | 92,812,089 |
| `eebb88bc` | 64458 → 64459 | 68820 → 68856 | 68888 | 73,394,498 | 92,769,872 |
| `9ef892cc` | 64458 → 64459 | 68820 → 68856 | 68888 | 73,394,749 | 92,770,123 |

After the frontend changes, the earlier numeric cutoff missed this
work entirely. A scan of installs at 100M steps found the same origin,
sequence of heads and relative costs. The first two revisions agree
on all 9,793 recorded comparisons at the default thresholds after
omitting the inspection serial and on all three coverage summaries.
The third revision also reproduced every default comparison on the
second, including its serial. The tables below use the first
revision's IDs unless stated otherwise.

### Pending equations

One `Unify.retry` pass was in progress at the start. No new pass,
`wake` or `use_injectivity` call began in the interval. Every row
entered `equate_retried` at level 9 with inversion depth zero and no
guard. The first five returned successfully with unchanged queue
identity, solution count and meta count. The last row ends inside
the next installation.

| Visit | Left | Right | Argument depth | Completed entries on entry | Steps |
| ---: | --- | --- | ---: | ---: | ---: |
| 0 | Σ | ?68791 | 3 | 0 | 807,951 |
| 1 | Σ | ?68792 | 3 | 1 | 8 |
| 2 | Σ | ?68791 | 2 | 1 | 807,951 |
| 3 | Σ | ?68792 | 2 | 2 | 8 |
| 4 | wosetstr | ?68791 | 2 | 2 | 17,759,444 |
| 5 | wosetstr | ?68792 | 2 | 3 | 12 so far |

Visits 0 and 2 share their left operand. The two right operands have
distinct identities but matched in three graph steps. Visits 1 and 3
show the same pattern. A structural key alone would still miss both.
The [completed retry table](../../../decisions/1187_completed_retries.md)
requires equal argument depths. That depth limits injectivity in a
solving walk. The observed absence of inversion here cannot justify
dropping the check in general. Visit 1 also falls below the 4,096-step
admission threshold.

### Who spends the steps

Assign each fuel decrement to the innermost active `unify` mode.
The counters include work by helpers called under that mode. A
separate timer covers outer partial application inspections, including
their children. Keep these two partitions separate.

| Mode | Entries | Exclusive steps |
| --- | ---: | ---: |
| Inspect | 7,462,612 | 19,374,208 |
| Read | 605,050 | 398 |
| Solve | 468 | 768 |
| Outside | 0 | 0 |
| Total | 8,068,130 | 19,375,374 |

The [32 inspections](inspections.csv) cover 19,374,606 steps.
Visits 0 and 2 each contain a read costing 807,296 steps. Visit 4
includes the following disjoint reads.

| Owner | Enclosing head | Steps |
| ---: | --- | ---: |
| 7056 | InducedRelation | 2,316,009 |
| 7057 | isOfHLevelΣ | 1,353,303 |
| 7072 | InducedRelation | 2,195,424 |
| 7073 | ≺×→≡→isWeaklyExtensional | 10,248,044 |

The last read alone costs 52.89% of the interval. The call enclosing
it is under `iswoset`. The two `InducedRelation` reads start at
different binder levels, 9 and 12.

## How much recurs

The [census](census.patch) observes successful `unify` returns
costing at least 4,096 steps with unchanged queue identity and the
original solution and meta counts. It keeps up to 16 completed pairs
in each of 4,096 buckets. Only candidates completed before the new
call started qualify. The default run displaced 4,234 entries.
A bounded hash selects a bucket. It establishes no equality.

For each side, wrap the operand as a single capture of fixed code
and call the existing `matching_captures` on a shallow copy of the
state with fresh capture scratch and private fuel. The copy uses the
depth at the start of the interval. Failed comparisons include budget
misses. These searches never spend the checker's steps. They also
cannot certify a replay, a stable solution history or the validity of
an arbitrary nested call in another inspection.

[Coverage](coverage.csv) sorts calls by start and then by decreasing
end, counting an outer interval only once. Each row below adds a
condition to the preceding row for Inspect. The first row includes
all qualifying reads. The shadow trace measures the work *inside*
a repeated call. It cannot predict what later cache hits would
change if that call disappeared.

| Required match | Calls | Outermost | Covered steps |
| --- | ---: | ---: | ---: |
| All | 9,752 | 12 | 19,361,621 |
| Bucket, level, counts and queue | 9,093 | 61 | 18,645,639 |
| Both ordered capture graphs | 2,123 | 128 | 15,955,248 |
| Mode, origin, inversion and argument depths | 601 | 65 | 7,370,042 |
| Current runtime depth no greater | 264 | 42 | 3,498,546 |
| Same inspection | 158 | 23 | 1,755,016 |
| Both operands physically identical | 0 | 0 | 0 |

Eight lambda pairs account for 1,531,648 of the 1,755,016 steps
in the [23 outermost intervals](duplicates.csv). No expensive call
matched its own left and right graphs directly. Of the 41 qualifying
Solve calls, four matched earlier operand pairs and none matched
the full context. The four overlap within visit 2.

| Minimum steps | Budget per side | Inspect search steps | Same-owner coverage |
| ---: | ---: | ---: | ---: |
| 4,096 | 512 | 29,411,241 | 1,755,016 |
| 4,096 | 128 | 8,927,463 | 1,686,821 |
| 1,024 | 128 | 34,545,674 | 2,589,589 |

The search column includes every eligible candidate in each selected
bucket, even after a match. It excludes hashing, table maintenance
and the separate direct comparison. This rules out copying this
exhaustive survey into the evaluator. A cheap discriminator or a
policy using existing lookups can cost much less.

## What the existing table loses

In inspection 7073, comparison 5786 took 916,932 steps. Comparison
8601 at the same binder level 12 and a shallower runtime depth took
917,444. Its shadow match with 5786 cost eight steps. The ordinary
lambda table had saved the first body as entry 73288 in the bucket
starting at slot 96. Sixty more bodies went into that bucket before
the next call. Entry 74426 displaced it on the fourth insertion.

The [retention experiment](retention.patch) changes only replacement.
If the first slot holds a body above or at the chosen threshold and
strictly more expensive than the new body, keep it and rotate the
other three slots. Otherwise rotate all four. Cost is the fuel spent
on the completed body after the failed search. This keeps the 32 × 4
capacity, original probe order within each table, existing capture
checks, backoff, 192-step admission, lifetime and replay rules.

| Minimum cost to protect | Protected hits | All hits | Interval steps |
| ---: | ---: | ---: | ---: |
| Disabled | 0 | 5,560 | 19,375,374 |
| 262,144 | 6 | 4,904 | 18,590,712 |
| 65,536 | 38 | 4,861 | 19,022,601 |
| 4,096 | 52 | 4,612 | 18,929,385 |
| 0 | 199 | 4,679 | 18,938,364 |

The [best sampled policy](retention.csv) saves 784,662 steps
(4.05%) despite fewer total hits. Protecting a slot can displace
other useful reads. A protected hit means the entry survived at
least one insertion at the front. It might still have been present
under FIFO. Summing the saved prices would overstate the benefit.

The [audit](audit.patch) repeated each of the [six hits](audit.csv)
on a fresh fork with ordinary replacement, fresh inspection state
and a 16M-step limit per check. All succeeded with no replay, unchanged
depths, solution and meta counts and queue identity. This tests those
visits only. The shadow tables, recording and audits have substantial
costs of their own and are excluded from the instruction comparison.

## Cost of the policy through the same installation

The [clean pilot](pilot.patch) on `eebb88bc` applies the 262,144
policy from process start. It adds one integer to each admitted
lambda entry. It includes no census, counters for the table or audit.
The control uses the original entry layout. Both use the same
measurement driver and [checkpoint](checkpoint.patch).

| Metric | FIFO | Pilot | Change |
| --- | ---: | ---: | ---: |
| Steps | 92,769,872 | 91,989,522 | −0.84% |
| Instructions | 175,462,422,480 | 173,887,716,009 | −0.90% |
| Allocated bytes | 28,911,339,704 | 28,637,340,328 | −0.95% |
| Peak resident bytes | 447,938,560 | 465,125,376 | +3.84% |

[Measurements](totals.csv) are in execution order. Each column
uses the median of three fresh processes per policy with both
experimental EvalJIT hooks off. The 780,350-step reduction includes
the cost before the interval. The earlier instrumented driver with
the policy on from the start spent 4,312 extra steps before entry.
Keeping the same number of slots permits changes in the retained
graphs. The RSS increase remains a reason to investigate before
adoption. These samples cannot attribute the change in RSS to
specific objects.

A single pair with the two private EvalJIT hooks enabled (`peak`)
retired 0.72% fewer instructions with the policy. Both policies
reached the same step counts as with the hooks off. Three more
single pairs with hooks off completed with byte-identical standard
output. Instruction differences were −0.81% on Woset (`b`), −0.04%
on Subst (`s`) and +0.01% on Hexagon (`h`). Allocated bytes were
unchanged on the first two and rose by 40 on Hexagon. Treat small
differences in isolated pairs cautiously.

In a separate 100M-step run without the cutoff, both policies
exhausted fuel at origin 11570 with 64,475 solutions, 68,889 metas
and 33 postponed entries. Matching counters do not establish equal
progress inside a comparison.

## Follow-up on stuck applications

Revision `02a3e265` includes a new 64-step reflexivity test for
stuck spines from `a5b7685d`. The same two installations now span
**19,865,643 steps**. Of these, 19,864,436 belong to Inspect, 398
to Read and 809 to Solve. All 32 inspections still succeeded without
replay. Visit 4 costs 18,208,513 steps, including 10,506,766 for
weak extensionality. Each expensive Σ visit costs 828,551.

The [updated census](spine_coverage.csv) finds 23 disjoint repeats
within inspections covering 1,798,652 steps. The 4,096-step minimum
now selects 14,114 Inspect calls. The survey spends 49,494,207
private steps comparing their operands to prior candidates.

A [separate experiment](spines.patch) toggles the spine probe and
lambda replacement **only inside the interval**. All five runs enter
with 25,189,681 steps left from 100M and stop after installing 68856.
Every skipped probe falls back to ordinary stuck-spine comparison.
The [counters](spines.csv) include the nine Solve probes costing 41
steps wherever they remain enabled.

| Skip spine test | Protect expensive reads | Steps | Change |
| --- | --- | ---: | ---: |
| Never | No | 19,865,643 | baseline |
| Always | No | 19,375,374 | −2.47% |
| Only in Inspect | No | 19,375,415 | −2.47% |
| Never | Yes | 19,061,503 | −4.05% |
| Only in Inspect | Yes | 18,590,753 | −6.42% |

The original test succeeds on 230 of 108,460 Inspect calls (0.21%)
and costs 490,054 steps in that mode. Disabling it there saves
490,228 steps including the change in later work. Combined with
retention the saving is 1,274,890 steps, 1.35% of this driver's
94,675,962-step prefix. The two changes interact. Removing work
also removes some opportunities to probe. These results concern
one interval and say nothing about the benefit of matching spines
in the mutual definitions that motivated the test.

Use the same five common patches below on `02a3e265`, then apply
either `census.patch` or `spines.patch` alone. For both, use
`TRIAL=off CUT=64459` and 100M steps. For the census set
`AT_META=68820 AT_METAS=68888 MINIMUM=4096 BUDGET=512`. For the
second experiment set `SKIP` and `PROTECT` from spines.csv. The
`interval` line gives starting fuel and elapsed steps. Each
`spines` line gives mode, calls, successes and probe steps.
Only the earlier clean pilot was used for instruction comparisons.

## Reproduction

Use the pinned Cubical checkout linked above, OxCaml 5.4.0+ox,
one native worker and Dune's release profile. The instruction and
resident memory counters here come from macOS arm64. Use disposable
archives of the indicated revisions. Set `BENCH` to the absolute path
of this directory, `UPSTREAM` to the Cubical checkout and `ROOT`
to `Relation/Binary/Order/Woset/Simulation`. Apply these patches
in order to each archive.

```sh
git apply "$BENCH/../2026_12_15_eval_jit_glue/trial.patch"
git apply "$BENCH/../2026_12_15_eval_jit_inputs/peak.patch"
git apply "$BENCH/../2026_12_15_eval_jit_consumers/prefix.patch"
git apply "$BENCH/../2026_12_15_eval_jit_warmup/warmup.patch"
git apply "$BENCH/../2026_12_15_reopened_variables/cut.patch"
```

Apply only the additional patches for the chosen experiment below.
Rebuild before measuring. For example, the control at `eebb88bc`
uses the following commands.

```sh
git apply "$BENCH/checkpoint.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
CUT=64459 TRIAL=off /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe \
  check --jobs 1 --eval-mode native --diagnostics compact \
  --max-steps 180000000 --include "$UPSTREAM" "$UPSTREAM/Cubical/$ROOT.agda"
```

* For the timed pilot apply `pilot.patch` after `checkpoint.patch`.
  The driver reports allocated bytes last on the `stats` line.
  Subtract the penultimate field of `stop` from the limit. The
  intentional interruption after `stop` produces exit 3. Set
  `TRIAL=peak` for the private EvalJIT pair. For 100M-step runs set
  `CUT=0`, a 100M limit and the [corresponding root](../2026_12_15_eval_jit_warmup/README.md#fixed-budget-comparison).
* For the census use `census.patch` alone. On `fb832f99` set
  `CUT=64496`. On `eebb88bc` set `AT_META=68820 AT_METAS=68888
  CUT=64459`. To locate the latter first use `LOCATE=1 CUT=0`
  with 100M steps. The scan reports solved count, origin, installed
  meta, meta count, queue length and remaining fuel. For the
  `9ef892cc` repeat, keep the 100M limit and use `LOCATE=1`
  with the second revision's target and cutoff. For each census
  set `MINIMUM` and `BUDGET` to one row of the search table. Capture
  standard error in three logs in that order.
* For the replacement trace use `retention.patch` alone on
  `fb832f99` with `CUT=64496 WHOLE=0 SAVES=1`. Select the cost with
  `KEEP`, using `-1` for FIFO. The `window` fields follow retention.csv
  after the threshold, with a final event count. A `save` reports
  entry, inspection, slot, start, end, level, depth, body cost,
  protected offset and displaced ID. A `use` identifies a hit on
  a protected entry. Use `WHOLE=1 SAVES=0 KEEP=262144` to measure
  earlier work. For the audit add `audit.patch` to the replacement
  trace with `WHOLE=0 KEEP=262144`. Join `audit` to `use` by entry
  and start step.

### Read the census

Run from the current repository with the three logs available.

```sh
dune exec .x/bench/history/2026_12_15_conversion_retries/aggregate.exe -- \
  4096 512 large.log 4096 128 shallow.log 1024 128 small.log
```

The [aggregator](aggregate.ml) prints coverage.csv and reports
search, direct and first same-owner match costs on standard error.
The [Agda model](aggregate.agda) proves that ignoring contained
visits charges each outer call once given a correctly classified
forest. [Native tests](aggregate_test.ml) exercise sorting, filtering
and disjoint coverage on the recorded samples. Neither establishes
that two comparisons are interchangeable.

* `queue` includes visit index, start, completed cursor, guard,
  origin, level, inversion, argument depth, solved count and pending
  length. `raw` compares two visits by index and records operand
  identity bits and signed graph costs with a 32,768-step budget
  per side. Negative costs are misses.
  `span` gives start, end, duration, depth, level, origin, solutions,
  queue identity, operation, outcome and two heads with hashes.
  `global` resolves selected head IDs. A hash never certifies a hit.
* `owner` gives inspections.csv. `mode` gives mode, entries and
  exclusive steps. `totals` gives completed pairs, requested replays
  and bucket evictions. `events` counts wakes, new passes and calls
  to injectivity in the window.
* `pair` fields follow duplicates.csv after the duration column.
  Read flag bits 1 through 32 in the order of the six successive
  filters after All. Mode 2 is Inspect and 3 is Solve. The last
  four numeric fields are direct cost, total probe cost, first
  qualifying match cost and previous serial. Left tags in the
  duplicate sample are lambda (L), definition (D), constructor (K)
  and field transport (F). Select Inspect with bit 16, sort by
  start and then descending end, discard contained intervals and
  sort by duration to obtain duplicates.csv.
