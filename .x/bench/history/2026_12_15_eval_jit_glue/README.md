# Skip a repeated Glue opening in EvalJIT

A private checker using [two guarded openings](../../../../agda-oxide/jit/eval/README.md#skip-a-repeated-glue-opening)
saved 1.63% of retired instructions and 3.49% of cumulative allocation
on the 100M-step Woset Simulation prefix. Median peak RSS increased
0.51%. The installed checker uses the shared kernel helpers. It has
no observation driver. RuntimeJIT and native emission were unchanged.

## Find a producer whose output is consumed immediately

An exploratory survey at `2b1f801f` measured the work inside eligible
full-slice applications at origin 11452 through 35M steps. It counted
fuel and sampled managed allocation around the ordinary call. Five
solutions (54291, 54310, 54306, 54300 and 54257) each ran 6,543 times.
Two produced a transport directly and three used it in a PathP.
The calls included about 1.10 GB of allocation in total, including
instrumentation. Inclusive measurements overlap with nested calls.
They locate work and give no estimate of the removable fraction.

The closures had distinct environment lists. Successive calls could
agree on all twelve operands and the fresh interval point. In the first
sample, opening the family cost 17 of 42 ticks. It built an endpoint
Glue whose shared partial union needed four values at slots 1, 3, 4
and 8. Slots 8 and 3 also supplied the constant level and base type.
The result depended on the current base. This led to specialization
of the opening and classification, leaving the endpoints to the kernel.

The [trial](trial.patch) selects the zero extent, no surplus arguments
and a lambda with body `f (… i)`, where `f` comes from a slot and
`i` is the point. It runs across the import closure without origin,
module or solution filters. Each hit still computes the fresh bound.
A miss opens exactly once. No branch is compiled to machine code.

## How much state to keep

Use the two latest successful installations in one record-line scope.
Intervening families can displace useful evidence. A miss that cannot
produce a guarded plan leaves both entries intact. The 35M prefix had
60,459 candidates and the 100M prefix had 233,799.

| Entries | Installs at 35M | Hits at 35M | Installs at 100M | Hits at 100M |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 16,403 | 20,215 | 64,294 | 78,860 |
| 2 | 3,822 | 32,796 | 14,610 | 128,544 |
| 4 | 3,822 | 32,796 | 14,610 | 128,544 |

The [capacity experiment](capacity.patch) uses a circular array for
one or four entries. Compare counts only. The two-entry implementation
checks two fields directly. Doubling capacity again saved no openings.
Storage is bounded per scope, but the retained operands can point into
large graphs. The guard checks at most 48 syntax nodes and 16 cells per
entry. A run of k matching calls opens the family once while its plan
remains resident and all guards hold.
Each hit still pays for guard checks and the residual computation.

## Whole-checker cost

Use [raw process rows](totals.csv) on macOS arm64 with OxCaml 5.4.0+ox,
one worker and Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Use the independent median of each metric over three fresh processes.
Within each comparison the order was A, B, B, A, A, B. Units are decimal.
The host ran other work during these trials.

| Woset Simulation (w) | Retired instructions, G | Allocated GB | Peak RSS MB |
| --- | ---: | ---: | ---: |
| before, ordinary kernel at `a26315cf` | 206.136 | 32.207 | 1,107.59 |
| after, shared kernel functions only | 206.141 | 32.207 | 1,109.97 |
| off, disabled trial hook | 206.121 | 32.249 | 1,104.46 |
| plan, interpreted openings | 202.756 | 31.124 | 1,110.05 |

Extracting the kernel operations changed median instructions by +0.0025%
with identical allocation. Against the same binary with the hook off,
the plan saves 3.365G instructions and 1.125 GB including observation,
installation, guards, counters and misses. Against the ordinary checker
after extraction, the savings are 1.64% and 3.36%. All w rows ended
with resource exhaustion (exit 3). The instrumented 100M rows agreed at
origin 11459 with 64,495 solutions, 68,925 metas and 32 pending constraints.
At 35M the corresponding tuple was (11452, 64486, 68925, 0).
These are equal-budget prefixes. Woset Simulation remains incomplete.

In separate verification runs, snapshot the pre-opening state and
copy the line and bound tables. On every hit, force the ordinary
application, classify the type and run the ordinary Glue transport.
Compare the returned value structurally, remaining fuel and depth.
All 128,544 hits agreed on w. Their full continuations including opening
used 4,440,600 ticks. The omitted openings accounted for 2,383,896 ticks,
which the plan charged in full. The savings come from executing fewer
operations under the same allowance. The driver vetoed 2,953 observations
on effect checks. The [specification](../../../../agda-oxide/jit/eval/glue.agda)
separates the assumptions of stable inputs and exact cost from the
continuation proof.

## Other Cubical roots

One pair per root uses the same options and budget. Differences this
small do not establish a speedup. The completed roots had identical
standard output. Separate verification runs on h and p agreed on all
1,062 hits each, with 19,098 opening ticks credited per root.

| Key | Path under Cubical, without extension | Status | Candidates | Hits | Instructions vs off |
| --- | --- | --- | ---: | ---: | ---: |
| g | Algebra/Group/GroupPath | exhausted | 1,053 | 0 | +0.028% |
| h | HITs/SmashProduct/Hexagon | checked | 2,536 | 1,062 | <0.001% decrease |
| p | HITs/SmashProduct/Pentagon | exhausted | 2,456 | 1,062 | −0.009% |
| b | Relation/Binary/Order/Woset | checked | 119 | 0 | +0.090% |
| s | Displayed/Subst | checked | 112 | 0 | +0.186% |

Both g runs stopped at (1778, 58381, 62353, 1) and both p runs at
(6459, 107647, 112444, 0). The `hit_ticks` column includes the residual
continuation. In the `off` mode observation is disabled. The empty
columns for the ordinary binaries mean there was no hook.

## Reproduction

Use a disposable archive of `125c73d5` outside any repository. Set
`BENCH` to this directory's absolute path and `UPSTREAM` to the pinned
Cubical root. Put the pinned compiler and Dune on PATH. The two ordinary
controls used `a26315cf` and `bb89b82d` with only an exit handler in
`agda-oxide/bin/ag2o.ml` to print `Gc.allocated_bytes ()`. For the private
checker run the following commands.

```sh
git apply "$BENCH/trial.patch"
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
cp _build/default/agda-oxide/bin/ag2o.exe active.exe
TRIAL=plan /usr/bin/time -lp ./active.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps 100000000 --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `TRIAL=off` for the control and `TRIAL=verify` for the much more
expensive differential check. The `stats` fields are mode, candidates,
installations, hits, vetoes, hit ticks, comparisons, credited ticks in
verification and allocated bytes. The `end` fields are origin, solved,
metas and pending. To repeat the capacity comparison, additionally apply
`capacity.patch` and build with `capacity` set to 1 or 4. Use both
35,000,000 and 100,000,000 steps. The entry points use TrustedEval.
The checks cover these executions and leave general refinement open.
