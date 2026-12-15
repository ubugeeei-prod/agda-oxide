# Route path comparisons and open both Glue arguments

The new [EvalJIT rule](../../../../agda-oxide/jit/eval/glue_opening.mli)
retained all 20,638 left hits in the Woset prefix. It reduced entries
into the candidate handler from 3,211,405 to 27,866. With the split
evaluator, pairing both sides saved 17,868,672 allocated bytes.
The change in whole-process instructions was small. The installed
checker keeps the ordinary evaluator.

## Find a dispatch point

The primitive branch in conversion runs after both arguments have
already been opened. It cannot remove the left work. In the
[survey](survey.patch), a saturated right Glue type appeared 55,614
times after earlier rules and warmup. Only 35,398 right bodies
applied the primitive directly. All 20,638 previous left hits were
in that subset, including all 1,766 openings costing at least 128
steps. All right hits in the final audit used a rigid face of the
form `max (neg i) i`.

The projection check already matches both bodies. In its variable-head
arm select `vk (f v0)` against `g (λ x → body)`, leave projection
checking with the kernel and reuse the decision after the completed
comparison cache. This is a bounded syntactic filter. The shared
match still runs on unrelated comparisons. We measured its cost
with the handler disabled.

## Admission after the preceding rules

[Independent counters](observations.csv) with the earlier Glue transport
and transport prefix rules active gave these counts. A candidate passes
the checks on observers, the shape of the left and the actual right
result. A right opening can finish before a left guard fails.

| Driver | Starts | Reached | Candidates | Plans | Left hits | Right hits | Keep | Drop |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Broad census | 168 | 3,211,405 | 26,363 | 1,047 | 20,638 | 0 | — | — |
| Broad local trial | 168 | 86,547 | 806 | 124 | 267 | 0 | 0 | 75 |
| Routed left census | 62 | 27,866 | 26,295 | 1,047 | 20,638 | 0 | — | — |
| Both, local trial | 62 | 27,866 | 26,295 | 1,047 | 20,638 | 26,139 | 1 | 0 |

Each surviving visit enters the existing 1,024-entry policy before
testing observers or trying a plan. Replacements and negative guards
remain in the stream. Only a normally completed left hit can earn
credit. Reentry rules still apply. We give no additional credit for
a second opening or for the 5,501 right-only successes. A new active
set of earlier rules starts a fresh trial. One keep concerns one
local trial. A short stream cannot decide.

At the previous price the optimistic screen for the new branch gives
`6 × 20638 − 27866 − 32 × 62 = 93978` units. Charging 32 units for
each of the 1,047 preparations instead leaves 62,458. Those estimates
use uncensored left hits as upper bounds. Neither estimate pays for
changing the common match. Compare the processes below before enabling
the hook. No history or price parameters changed.

## Isolate the openings

[The fixture](pair_cost.ml) runs 262,144 pairs in groups with changing
fresh points. Use a 12-slot path, a live base application and a rigid
right face. Every group starts with ordinary openings and pays for
observation in the active settings. The fixture checks both faces,
fuel and depth. It excludes admission, shape routing and conversion.
All [three rotations](fixture.csv) matched within each group size,
leaving 97,902,837 fuel and zero depth.

| Calls per group | Ordinary instructions | Left only | Both | Both vs ordinary | Allocated bytes, both |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2,717,932,920 | 3,161,283,836 | 3,161,428,275 | +16.32% | 994,064,784 |
| 4 | 2,715,107,660 | 2,579,251,821 | 2,334,244,627 | −14.03% | 808,466,832 |
| 32 | 2,713,920,031 | 2,409,630,345 | 2,093,214,410 | −22.87% | 754,334,096 |
| 1,024 | 2,714,138,861 | 2,386,591,509 | 2,060,737,186 | −24.07% | 746,842,512 |

Ordinary allocation was 943,733,136 bytes throughout. The largest
median peak RSS was 12,386,304 bytes. A one-use plan pays the entire
training cost and saves no work.

## Whole checks

[Three runs](runs.csv) per setting on `206ffd91`, one checker worker,
100,000,000 steps and the same cutoff as the
[previous trial](../2026_12_15_glue_openings/README.md). Earlier rules
remain active. The table uses the second rotation of configurations
(the `f_` rows) and reports medians. The prior build has the previous
experimental driver with its left hook off. The remaining rows share
a single binary.

| Mode | Instructions | Allocated bytes | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| Prior build | 159,979,094,719 | 25,378,231,736 | 467,812,352 |
| New dispatch, handler off | 160,005,402,449 | 25,378,231,792 | 468,926,464 |
| Broad left | 160,388,682,126 | 25,372,489,104 | 473,071,616 |
| Routed left | 160,180,271,863 | 25,372,489,072 | 477,282,304 |
| Both | 159,991,261,931 | 25,360,360,608 | 467,714,048 |
| Both, local trial | 159,992,000,438 | 25,360,363,120 | 466,272,256 |

The trial used 0.247% fewer instructions than the broad left hook,
0.008% fewer than the same binary with the handler off, and 0.008%
more than the prior build. An earlier [callback](callback.patch)
passed the release allocation check with a borrowed continuation
but raised the disabled median to 160,305,587,775 instructions from
159,996,890,129 in its prior control. Keep the projection check
in the caller. Both the predicate and the driver classifier carry
checked zero-allocation contracts.

The [integration runs](integration.csv) on `cd826c3c` used the newly
split evaluator. Both audits and local decisions matched the fixed
build. With the routed handler off and with the paired trial on,
median instructions were 163,385,400,192 and 163,315,468,385 (−0.043%).
Median allocation fell from 25,302,308,496 to 25,284,439,824 bytes
and peak RSS moved from 469,680,128 to 468,549,632 bytes. The
instruction ranges overlap. Some builds and measurements ran
concurrently. Treat these as local savings with no established
whole-check speedup.

### Correctness and cutoffs

In separate audit processes, replay a specialized right before
starting the left and replay the left before ordinary conversion.
Each replay uses an independent pre-opening snapshot as described
in the [first audit](../2026_12_15_glue_openings/README.md#correctness-and-controls).
Compare structural results, remaining fuel, depth, line count,
solved and meta counts and the identity of the pending list.
All 26,139 right and 20,638 left openings agreed. With earlier
rules off, all 27,770 right and 21,894 left openings agreed.
These are single-worker differential tests under TrustedEval.

All fixed runs spent 91,844,350 steps to installation 68856 at
origin 11459 with 64,459 solutions, 68,888 metas and 32 pending
entries. Exit 3 here is deliberate. The [uncut controls](controls.csv)
on Woset, Subst and Hexagon returned 0 with identical output and
no visits to the handler. The active setting added 64 allocated
bytes per process. Uncut Simulation exhausted the budget in both
settings at origin 11570 with 64,475 solutions, 68,889 metas and
33 pending entries. The trial saved 19,132,224 bytes and increased
instructions by 0.029% in that single pair. No stopped run supplies
a successful result or reusable history.

## Reproduction

Use the pinned OxCaml 5.4.0+ox and Cubical `f92da774`. Use macOS
`/usr/bin/time -lp` for retired instructions and maximum RSS.
The final `stats` field is allocated bytes. Run the fixture on
`206ffd91` with the new EvalJIT files and this report directory,
repeating the command in fixture.csv order and comparing stdout.

```sh
dir=.x/bench/history/2026_12_15_glue_dispatch
dune build --root . --profile release -j 4 "$dir/pair_cost.exe"
/usr/bin/time -lp "_build/default/$dir/pair_cost.exe" both 4
```

Build only in disposable copies. Follow the
[previous archive instructions](../2026_12_15_glue_openings/README.md#reproduction)
with `206ffd91` replacing `b58f38fd`. The common evaluator change
and old EvalJIT already exist in this archive. Apply only the
previous `trial.patch` after the three-way update. This is the
`prior` binary.

- For `survey` apply [survey.patch](survey.patch) to prior. In the
  zero-based `counts` line, positions 3 and 5 count direct bodies
  and right Glue results. Positions 16 and 17 count left hits with
  direct bodies and hits during whose right opening a Glue primitive
  was reached. Position 18 counts expensive hits with direct bodies.
- For `direct` add this revision's `glue_opening.ml` and
  `glue_opening.mli` to prior and apply [dispatch.patch](dispatch.patch).
  The `right` line reports attempts, openings, replays and paired hits.
  The `left` fields follow the previous report.
- For `callback` add [callback.patch](callback.patch) to direct.
  Build the checker executable alone for these private drivers.
- For integration start with `cd826c3c` and the updated EvalJIT
  directory. Take five paths from the previous archive setup,
  excluding `agda-oxide/semantics/core/eval.ml`.
  For each use `git merge-file --ours "$f" "$stock/$f" "$direct/$f"`,
  with stock from clean `206ffd91`. Copy the instrumented
  `agda-oxide/bin/eval_trial.ml` and apply
  [integration.patch](integration.patch) for the split evaluator.

```sh
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
TRIAL=peak ROUTING=old ACTIVE=0 STRIDE=0 SEED=0 FAMILY=off RESIDUAL=off \
WIDTH=1024 SAVING=5 SETUP=32 CUT=64459 LEFT=on WIDE=0 PAIR=1 LOCAL=1 \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Set `TRIAL` from the earlier column. Set `LEFT`, `WIDE`, `PAIR`,
`LOCAL` and `CUT` from the corresponding columns and use the listed
module under Cubical. For integration vary `LEFT` and `LOCAL`, set
`PAIR=0` when `LEFT=off` and `PAIR=1` otherwise, and keep the other
example settings. Use `LEFT=count` for observations and
`LEFT=audit` for replay. Keep both out of the process comparisons.
