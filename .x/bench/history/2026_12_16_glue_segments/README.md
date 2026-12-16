# Split a Glue opening around nested evaluation

[Decision](../../../decisions/2163_glue_segments.md) · [Raw runs](runs.csv) ·
[Shared table experiment](../2026_12_16_bound_queues/README.md)

The first guard recognizes a family with two projections and live
arguments feeding a path eliminator and a projection consumer. After
an ordinary opening returns Glue and costs at least 512 steps, retain
the blocked receiver's head and two projection IDs for this record-line
scope. Read the slots again on each entry. The two applications between
the projections and the resulting path can still force nested work.
Run them on the current state, including bound searches and table writes.

The second guard checks the partial function observed *after* that work.
Reuse `Glue_opening.apply_path` to evaluate both fields in the usual
order and select the current projection without constructing the pair.
On a miss use the ordinary path and consumer from this point. Retrying
the entire family here would run the nested work twice.

## How much work is left?

Count eligible visits after the preceding rules. The broad shape with
a physical family-body key installed 2,465 plans on Simulation at 100M
and entered none. Matching the live shape and the three IDs installed
48 and entered 2,417. Narrowing the initial shape filter to the two
projections had the same counts. Give credit only when both guards
succeed. The first entry can learn the partial call for the next visit.

| Census | Starts | Reached | Installed | Entered | Fused | First profitable count | Net |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Simulation 100M, preceding rules off | 52 | 135,829 | 48 | 2,417 | 2,369 | 22,916 | −123,279 |
| Simulation 100M, preceding rules on | 52 | 14,845 | 48 | 2,417 | 2,369 | 2,752 | −2,295 |
| Simulation 600M, preceding rules on | 96 | 94,359 | 92 | 15,618 | 15,526 | 16,239 | −4,275 |
| Hexagon | 5 | 425 | 1 | 69 | 68 | 98 | −177 |
| Sn/Multiplication | 5 | 635 | 1 | 104 | 103 | 133 | −177 |
| Nat/Root | 4 | 4 | 0 | 0 | 0 | 23 | −132 |

Use [residual admission](../../../decisions/1448_residual_admission.md)
with the existing provisional prices. For `s` starts, `n` visits and `y`
fusions, the balance is `5y − (n − y) − 32s`. A positive balance needs
`floor((n + 32s) / 6) + 1` fusions. These units express a hypothesis
about savings. They do not measure instructions or charge all initial
filter work. `Residual.forecast` returns no offer in every row. The CSV
records a missing offer as zero. The private bound rule still gets
2,595 hits covering 4,287,309 ticks in each Simulation census with
preceding rules on. Do not count those ticks again.

Separately, `nlocal` applied `Residual.enter` and `credit` within each
scope, with two windows of 1,024 visits and a 177-hit threshold per
window. A nested entry invalidates the enclosing ticket. One scope
dropped the trial and none kept it. The recorded 2,045 fusions after
that gate are a censored sample. Exclude them from the forecast.

## Process measurements

Use the same `replay` executable with the earlier rules active and
the new hook disabled or enabled, without census or replay. The
driver and hook lookup are present in both arms. These are marginal
costs in an experimental checker. Include setup and imports in every
fresh process. Medians of three at 100M, one pair elsewhere.

| Simulation | Hook | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | Off | 175,455,343,681 | 27,247,562,400 | 494,452,736 |
| 100M | On | 175,459,671,100 | 27,246,681,144 | 493,420,544 |
| 600M | Off | 1,010,206,057,830 | 165,613,553,816 | 1,783,414,784 |
| 600M | On | 1,010,313,141,728 | 165,607,733,976 | 1,665,957,888 |

Allocation falls by 881,256 bytes at 100M and 5,819,840 at 600M.
Instructions rise 0.0025% and 0.0106%. The completed controls change
by −0.0172% on Hexagon, +0.0406% on Sn and −0.0129% on Nat even
though Nat never enters a segment. Do not infer an instruction win
or a sustained RSS improvement from these small samples.

## Equivalence checks and limits

All 34 processes matched the corresponding ordinary stdout. Hexagon,
Sn and Nat completed. Simulation exhausted its budget (exit 3) in
both arms, including the longer run. At 100M the stop tuple (origin,
solved, metas, pending) was `11570 64475 68889 33`. At 600M it was
`11452 64499 68889 0`. These runs continue past the earlier table
experiment's fixed checkpoint. Zero pending at the limit does not
establish success.

Replay every entered segment against ordinary application and forcing
with a copy of the line and bound arrays, fresh evaluation cache and
cleared traces. Disable recursive segment dispatch during replay.
Compare returned values and bound tables with `Stdlib.compare`, and
check fuel, depth, solution and meta counts, pending list identity,
line count, table stamp and both observation flags. All 2,417, 69
and 104 entries matched at 100M on Simulation, Hexagon and Sn. The
600M Simulation audit matched all 15,618 entries, including the short
prefix. An earlier audit using structural inequality was interrupted
while traversing shared data. It is excluded from the results.

For the first 32 fused visits in each of the three 100M workloads,
compare failure and selected state at fuel 0, 1, half the observed
cost and cost minus one, and at depth ceilings equal to entry depth
and entry depth plus one. All 576 cases agreed. With demand active,
a changed path primitive or missing captures, all 288 attempts
declined before consuming fuel or depth. These checks exercise
specific TrustedEval executions. They provide no general proof.

## Reproduction

Use a disposable archive of `1eb1a35f`, the pinned OxCaml 5.4.0+ox
release compiler on macOS arm64 and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
From the repository root with `TREE` set to an empty directory
outside the repository, prepare the replay build as follows.

```sh
BENCH="$PWD/.x/bench/history/2026_12_16_glue_segments"
git archive 1eb1a35f | tar -x -C "$TREE"
FILE=agda-oxide/semantics/core/eval/eval_limits.ml
git show "aaf14b72:$FILE" > "$TREE/$FILE"
cd "$TREE"
git apply --no-index -p1 "$BENCH/driver.patch" "$BENCH/segment.patch"
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
SEG=on TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0 \
  PAIR=1 READBACK=on PATHS=off LEFT=on BOUNDS=on CUT=0 \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use the CSV environment, step limit and path relative to `Cubical/`
with the `.agda` extension. The [driver](driver.patch) includes the
earlier experimental rules and the counters. The [segment](segment.patch)
adds the two guards. For `early`, `match` and `guard` apply respectively
[identity.patch](identity.patch), [broad.patch](broad.patch) or
[limits.patch](limits.patch) after these two patches, independently,
before building. Those runs omitted `time -lp`. The `tight` census
used the earlier value comparison in the disabled replay branch.
Use `replay` to repeat it. Compare process costs only within the
`replay` build.

Read `Gc.allocated_bytes` from the final `stats` field. The `residual`
line gives starts through offer. Empty cells indicate unmeasured
fields. In the limits build, induced fuel failures also print `end`.
Only the last one on Simulation represents the final stop. All
patches are for measurement in the isolated tree only.
