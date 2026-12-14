# Specialize the consumer of a neutral transport

On the 100M-step Woset Simulation prefix, the [inspection plan](../../../../agda-oxide/jit/eval/README.md#specialize-repeated-transport-comparisons)
retired **3.50% fewer instructions** and allocated **3.14% fewer bytes**
than the [previous private EvalJIT](../2026_12_15_eval_jit_endpoints/README.md).
The checker still exhausted its step budget. The new plan omits
intermediate evaluation of families during comparison. The original
neutral applications still escape to their consumers.

## Where the values go

The [survey](survey.patch) tracks physical identities in a ring of
128 recent Glue results. It observes the first global application
collecting each result and records later visits while the result is
resident. Eviction can hide later uses. Several visits can refer to
one result.

| First global consumer | Results |
| --- | ---: |
| PathP | 71,538 |
| sym | 23,859 |
| compPathlEquiv | 23,859 |
| `_≡_` | 23,820 |
| `_∙_` | 21,715 |

All 164,791 hits reached one of those consumers. The survey counted
170,462 forces and 972 entries into shared readback. It also saw 164,784
non-reflexive comparisons involving a tracked value. All succeeded in
inspection mode and took 14 ticks. Repeated comparison of the same
dependent types also occurred outside this window. The final rule
does not depend on the producer or on the name of any global.

An exploratory scan of up to 64 previous partial application pairs
found only 238 matches in 806,845 sampled visits. Changing proof
arguments spoiled whole-spine reuse. For a transport the universe
and family can recur even with different faces and bases. This led
to a shorter key, with four entries per inspection.

## Admission experiments

A first implementation shared the observer used by the Glue producer.
Observing an outer read suppressed nested openings. Glue hits fell
from 164,791 to 153,787. Differential replay also found 72 incorrect
charges among 801,009 candidate hits. Each had previously cost 20
ticks but now cost nine. A failed comparison of captured environments
delays more graph comparisons by 256 ticks.

A separate observer plus a veto on all such capture decisions restored
every Glue hit. It allowed 665,261 prefix hits representing 3,562,983
ticks with no observed disagreements. The final version admits reads
during either stable phase, rejects transitions, and reserves an
additional 256 depth frames for bounded syntax and capture tests.
All versions below spend the observed ticks on a hit.

| Woset pilot, single pair | Before instructions | Trial instructions | Allocated bytes in trial |
| --- | ---: | ---: | ---: |
| Shared observer, rejected | 200,000,993,801 | 193,706,643,041 | 29,466,005,360 |
| Separate observer, veto all capture decisions | 200,031,016,134 | 194,564,452,619 | 29,370,812,688 |
| Stable phases before the extra depth reserve | 200,044,020,072 | 193,044,047,272 | 29,199,741,472 |

## Final comparison

[Raw samples](totals.csv) include process startup, observations,
guards, fallback and allocation. The first comparison alternated
base, final, final, base, base, final. Each column below is a median
over three runs. Values are byte counts or retired instructions.
Peak memory varies by run.

| Woset Simulation | Base | Final | Change |
| --- | ---: | ---: | ---: |
| Instructions | 200,060,354,867 | 193,067,830,011 | −3.50% |
| Allocated bytes | 30,145,923,072 | 29,199,742,224 | −3.14% |
| Peak resident bytes | 1,107,869,696 | 1,065,746,432 | −3.80% |

A separate counter run saw 800,812 hits in 1,640,230 attempts.
They represented 6,994,616 ticks of work replaced by charges.
Every Woset run stopped at origin 11459 with 64,495 solutions,
68,925 metas and 32 pending constraints. The prefix preserves the
original 164,791 Glue hits.

Comparison 2 used one pair per other root. No other root showed a
whole-process improvement in instructions. All three completed
checks had byte-identical standard output. Exhausted runs agreed on
the four counters at the limit, recorded in the CSV.

| Key | Path under Cubical | Status | Prefix hits | Instructions | Peak RSS |
| --- | --- | --- | ---: | ---: | ---: |
| w | Relation/Binary/Order/Woset/Simulation | exhausted | 800,812 | −3.50% | −3.80% |
| g | Algebra/Group/GroupPath | exhausted | 0 | +0.009% | −0.40% |
| h | HITs/SmashProduct/Hexagon | checked | 5 | +0.030% | −0.004% |
| p | HITs/SmashProduct/Pentagon | exhausted | 5 | +0.064% | −0.09% |
| b | Relation/Binary/Order/Woset | checked | 0 | +0.031% | +0.09% |
| s | Displayed/Subst | checked | 0 | +0.052% | −0.26% |

Comparison 3 used a single binary and one Woset run per mode.
Against the Glue-only setting, the final mode retired 3.54% fewer
instructions. Against both hooks disabled it retired 6.47% fewer
and allocated 9.45% fewer bytes.

The separate differential run on w, h and p checked all 800,822
prefix hits against ordinary comparisons and all 167,699 Glue hits
against ordinary evaluation. Prefix checks compared successful return,
remaining fuel, depth, replay requests, solution count, pending list
identity, capture delay and observation eligibility. The Glue driver
compared structural values, fuel and depth. A second Woset check
on `f4e5546d` reproduced the 800,812 prefix comparisons and the
same stop counters.

## Reproduction

Use the pinned OxCaml 5.4.0+ox and Dune on PATH. The measurements
used macOS arm64 and Cubical
[`f92da774dd687f717fd0db4e095768e1b73c7a8f`](https://github.com/agda/cubical/tree/f92da774dd687f717fd0db4e095768e1b73c7a8f).
The machine ran other work. The samples use a fresh process, native
evaluation and one worker. Report instruction counts with
`/usr/bin/time -lp`. GC allocation is cumulative through the driver's
exit callback. The counters for prefix reuse come from separate
`count` runs to avoid recording every hit in the timed process.

Create disposable archives of `65f70903`. In the final archive overlay
only `agda-oxide/jit/eval/` from `418e1e02`. This fixes the rest of
the checker across concurrent upstream changes. Set `BENCH` to the
absolute path of this directory, and `UPSTREAM` to the Cubical checkout.
In each archive first apply the
[opening driver](../2026_12_15_eval_jit_glue/trial.patch)
and [depth observer](../2026_12_15_eval_jit_inputs/peak.patch).

```sh
git apply "$BENCH/../2026_12_15_eval_jit_glue/trial.patch"
git apply "$BENCH/../2026_12_15_eval_jit_inputs/peak.patch"
```

Build the base here. In the final archive apply
[`prefix.patch`](prefix.patch) as well. It links the private conversion
driver with EvalJIT. For a separate survey build apply
[`survey.patch`](survey.patch) to a copy of the base instead.
Build and run each archive using

```sh
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
TRIAL=peak /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe \
  check --jobs 1 --eval-mode native --diagnostics compact \
  --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `TRIAL=peak` in both binaries for comparisons 1 and 2. The survey
prints a line per parent, force, readback or comparison to standard
error. Exclude this verbose build from the measurements.

| Final mode | Enabled operations |
| --- | --- |
| `off` | Both hooks disabled |
| `glue` | Previous Glue reductions and depth observation |
| `peak` | Glue reductions and transport prefixes |
| `count` | Both with prefix counters |
| `check` | Recompute every prefix hit in place |
| `verify` | Also check each Glue hit from a snapshot |

The `prefix` fields are attempts, hits, ticks and recomputed hits.
The `stats` fields are mode, Glue candidates, installations, hits,
vetoes, hit ticks, comparisons, opening ticks and allocated bytes.
On exhaustion `end` gives origin, solved, metas and pending. Only
successful roots have exit code zero.
