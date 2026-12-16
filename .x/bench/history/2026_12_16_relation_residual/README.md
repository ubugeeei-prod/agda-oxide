# Defer the second projected family and locate the remaining work

[Decision](../../../decisions/2266_relation_residual.md) ·
[Runs](runs.csv) · [Earlier rules](events.csv) · [Audit](checks.csv)

## Price the resumed comparisons

Start with the [single deferred family](../2026_12_16_family_captures/README.md)
after the earlier Glue, transport and projection rules. On checker
`3b2e0161` the [cost probe](costs.csv) counts every normal return of the
family reader. Split the opening cost at entry to ordinary conversion,
or assign the last tick of a fusion to conversion.

| Simulation 600M | Calls | Opening steps | Conversion steps |
| --- | ---: | ---: | ---: |
| Fused | 9,825,586 | 24,539,489 | 9,825,586 |
| Resumed | 158,625 | 28 | 1,110,375 |
| Ordinary selected | 4,392 | 4,612 | 4,440 |

All 158,625 resumes took seven conversion steps. The live receiver
index exceeded 32 on every one. The final argument also exceeded 32
on 9,840. The maximum live index was 40. Even eliminating all seven steps
would address just 0.1851% of the budget. Leave this limit alone.

Of the fused partners, 2,807,470 opened for zero ticks. The final
argument was a lambda on 1,461,961 visits. The new [pair guard](../../../../agda-oxide/jit/eval/projected_family.ml)
accepted 1,461,953. Only the existing profile is needed. Check both
current inputs and use the kernel rule before constructing either
application. No additional conversion is treated as equal.

## Whole-process cost

Use the median of three fresh release processes per row, including
training. Compare only `SEG=on DROP=on` with `FLOW` unset. Counters,
alternative readers and replay use separate binaries or runs.
Allocations are cumulative and maximum RSS is a peak, both in bytes.

| Checker | Limit | Reader | Retired instructions | Allocated bytes | Peak RSS |
| --- | --- | --- | ---: | ---: | ---: |
| `3b2e0161` | 100M | base | 168,272,686,329 | 25,044,362,312 | 484,229,120 |
| `3b2e0161` | 100M | candidate | 168,073,518,509 | 24,965,967,920 | 477,642,752 |
| `3b2e0161` | 600M | base | 955,777,717,041 | 151,428,401,008 | 1,775,124,480 |
| `3b2e0161` | 600M | candidate | 955,349,558,566 | 150,843,619,816 | 1,819,672,576 |
| `510c558e` | 600M | new_base | 957,021,223,790 | 151,428,401,008 | 1,775,845,376 |
| `510c558e` | 600M | new_candidate | 956,035,342,476 | 150,843,619,824 | 1,771,651,072 |

On the first checker, instructions fell by 0.1184% and 0.0448%.
Allocation fell by 0.3130% and 0.3862%. At 195,986 and 1,461,953
hits, the deltas equal 400 bytes per hit less eight bytes per process.
Peak RSS fell by 1.36% and rose by 2.51%. After the solved-spine
update, instructions fell by 0.1030% and allocation by 0.3862%,
16 bytes short of 400 per hit. Peak RSS fell by 0.24%. The RSS
effect varies between checker builds.

Two exploratory builds used the first baseline run for each limit.
`one` still bound the other point, saving 352 bytes per paired hit.
It could retry the relation guard on a miss and was discarded.
`two` used two syntax matches and skipped both bindings. The candidate
shares one bounded decoder and resumes a declined comparison once.
The individual runs cannot rank the two decoders reliably.

| Trial | 100M instructions | 600M instructions | 600M allocation | 600M peak RSS |
| --- | ---: | ---: | ---: | ---: |
| one | −0.1084% | −0.0882% | −0.3398% | −3.99% |
| two | −0.1354% | −0.1310% | −0.3862% | −0.11% |

Both Simulation limits stopped on the resource budget with status 3.
The origin, solved count, meta count and pending work matched at
`11570 64596 69010 33` and `11452 64620 69010 0`. Neither prefix
completed the module. The three controls completed with status 0.
The audit created no family profiles there. The candidate allocated
eight more bytes per process on each control on `3b2e0161`.

| Completed control, three runs per build | Instructions | Peak RSS |
| --- | ---: | ---: |
| SmashProduct/Hexagon | −0.0199% | −0.14% |
| Sn/Multiplication | +0.0137% | −0.04% |
| Nat/Root | −0.0894% | +0.19% |

## Check the live pair

Both long audits checked 9,984,211 decisions each. On the paired
route, actually instantiate right then left, check fuel, depth,
depth mark and block bound and apply ordinary `projected_family`.
On the single route materialize the selected closure and call
`same_projected_relation`. All results matched. Among the paired hits,
916,933 had a common receiver position and 545,020 had different
positions. All paired hits selected the right side, as expected from
the hint. [Native tests](../../../../agda-oxide/jit/eval/projected_family_pair_test.ml)
also exercise explicit left selection and guard failure.

Replay the first selection and every 997th thereafter on a snapshot
with the earlier hooks disabled and the original inspection replay
flag. All 10,019 samples agreed on the four resource counters above,
both watches, line count, solved count, meta count, pending work and
replay. Each audit covered 9,861 fused, 151 resumed and seven ordinary
returns. The [capture model](../../../../agda-oxide/semantics/core/unify/unify_spines.agda)
proves a separate statement about lookup under two binders.

## What the family hint missed

Measure each successful operand opening in the remaining branch of
`compare_open`, including modes outside inspection. The parent
comparison may still fail. Exclude conversion costs from the sum. In the [source census](sources.csv) there were no nested
openings at this boundary or dropped keys. The total was 170,786,396
opening steps. The three largest groups together accounted for 67.6% of this total.

| Head and arity in this run | Positive-cost openings | Steps |
| --- | ---: | ---: |
| Variable applied once on the right | 216,088 | 54,237,898 |
| Definition 569 with ten arguments, both sides | 3,447 | 36,200,652 |
| Meta with 19 arguments, both sides | 32,052 | 25,087,719 |

Follow the right applications into [path evaluation](paths.csv).
Two groups with at least 512 ticks per opening used the same kind
of projection consumer. All 52,330 reached an interior path body
and returned a definition. The outer consumer took zero ticks.
Similar syntax also occurred under cheap identity consumers.

| Expensive right opening | Calls | Evaluate path | Apply path body | Total with eliminator |
| --- | ---: | ---: | ---: | ---: |
| Projected path hint | 30,460 | 24,051,018 | 4,575,950 | 28,657,428 |
| Other path application | 21,870 | 17,771,901 | 3,291,556 | 21,085,327 |

Of the 41,822,919 steps evaluating those path expressions, returned
transport regions accounted for 11,821,806, live bound walks for
3,682,739 and projection for 2,588,438. Subtract nested measured
regions from each enclosing one. This leaves 23,729,936 steps
unclassified. The 7,867,506 path-body steps and 52,330 eliminator
ticks are outside that breakdown. These totals describe work reached
by the current evaluator. They do not establish how much can be skipped.

## Reproduce

Start with `trunk` from the [capture recipe](../2026_12_16_family_captures/README.md#reproduce).
Use OxCaml 5.4.0+ox, macOS arm64, one worker and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Use a fresh disposable
`$TREE` for each build. Set `$HERE` to this directory in the checkout.
Apply linked patches inside the disposable tree with
`git apply --no-index -p1`.

From the checkout root, update the previous driver to `base`. The
[merge patch](merge.patch) keeps both the driver's depth mark and
the new block bound. It preserves the existing hooks in the other
two overlapping files.

```sh
SP=agda-oxide/semantics/core/unify/unify_spines.ml
git diff 0d45ed2e 3b2e0161 -- agda-oxide/semantics \
  ':!agda-oxide/semantics/core/eval/eval_limits.ml' \
  ':!agda-oxide/semantics/core/term/term.ml' \
  ":!$SP" | (cd "$TREE" && git apply --no-index -p1)
git archive 3b2e0161 agda-oxide/syntax | tar -x -C "$TREE"
(cd "$TREE" && git apply --no-index -p1 "$HERE/merge.patch")
```

* For `meter`, `sources`, `trace` and `one` add [meter.patch](meter.patch),
  [sources.patch](sources.patch), [trace.patch](trace.patch) and
  [single.patch](single.patch) respectively to separate copies of `base`.
  For `regions` add [regions.patch](regions.patch) to `trace`.
* For `candidate` take the committed library and kernel entry on `base`.

```sh
LIB=agda-oxide/jit/eval
git diff 510c558e 3c75be93 -- "$SP" |
  (cd "$TREE" && git apply --no-index -p1)
for file in projected_family.ml projected_family.mli
do
  git show "3c75be93:$LIB/$file" > "$TREE/$LIB/$file"
done
```

* For `two` and `audit` add [inline.patch](inline.patch) and
  [audit.patch](audit.patch) to separate copies of `candidate`.
* For `new_base`, `new_candidate` and `new_audit` apply this update
  to `base`, `candidate` and `audit` respectively.

```sh
git diff 3b2e0161 510c558e -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Use the [release build and run commands](../2026_12_16_projection_tails/README.md#reproduce)
with `TRIGGER=path` and the root under `Cubical/`, limit, `SEG`,
`DROP` and `FLOW` in [runs.csv](runs.csv). Leave blank settings unset.
For `SEG=census` set `LEFT=count BOUNDS=count`. Take instructions and
maximum RSS from `/usr/bin/time -lp` and allocation from the final
`stats` field. Compare stdout, exit, non-allocation statistics and
stop fields within each checker, root and limit.

### Read the counters

* `events.csv` reads `links` 0–8, `bodies` 0–1, `fields` 6 and `route` 0.
  `checks.csv` records `verdicts` followed by `links` 9–14. The audit
  aborts on any disagreement.
* `costs.csv` uses five blocks of 128 `costs` counters, in row order.
  Read offsets 0–2, 24–25, 41, 47, 5 and 56–67. Sum 68–93 for the last
  column. Slot counts apply to recognized direct partner relations.
  Only normally returned comparisons contribute, so these counts
  differ from the individual opening totals.
* `sources.csv` reads `source11` in descending exclusive work order.
  Compute the key as `2 * (32 * head + arity) + side`, with 0 for the
  left operand and 1 for the right. Heads 65536–65540 denote
  variable, meta, projection, constructor and other. The walk stops
  at 24 applications. Cost buckets are disjoint. `nested` records
  the aggregate cost, nested visits and lost keys.
* `paths.csv` reads offsets 0–25 of the first ten 32-counter `stages`
  blocks in `regions`. Even blocks cost below 512 steps. Cross-check
  0–17 against `trace` and total steps against source key 4194307.
  The additional counters separate completed nested regions using
  fuel differences. The probes are for this single-worker run only.
