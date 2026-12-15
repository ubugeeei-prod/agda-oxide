# Sample EvalJIT history during an existing check

The [previous prior](../2026_12_15_residual_admission/README.md)
needed observations after the first local loss. Obtaining them with
a separate unrestricted pass cost 159.8 or 172.6 billion retired
instructions on the fixed prefix. A [sampled profile](../../../../agda-oxide/jit/eval/README.md#collect-a-prior-in-the-current-pass)
now uses the current check. Probes share each read with the local
trial while it runs. After rejection, occasional guarded reads still
cover the suffix. The driver remains opt-in.

## What the collector costs

The [accounting fixture](sample_cost.ml) runs sixteen fresh streams.
Each has 2,097,152 reached dispatches with a restart every 32,768
entries. One in eight entries or two in eight earn credit, alternating
between streams. Each lane covers all offsets a whole number of times.
The same price as the prior trial gives zero or 1,046,528 units per
stream. The [arithmetic model](sample_cost.agda) checks the expected
totals given the periodic counts. The executable checks exposures,
starts, samples, both projections and net offers.

| Stride | Probes | Median instructions | Allocated bytes |
| ---: | ---: | ---: | ---: |
| 1 | 33,554,432 | 1,341,313,342 | 2,832 |
| 16 | 2,097,152 | 973,787,123 | 2,832 |
| 64 | 524,288 | 913,254,437 | 2,832 |
| 256 | 131,072 | 898,366,409 | 2,832 |
| 1,024 | 32,768 | 894,452,972 | 2,832 |

Each [process](collector.csv) returns the same 8,372,224 total. The
instruction count includes startup, the loop, setup, review, assertions
and output. Allocation covers the sixteen streams through their checks.
Entry and credit have checked zero-allocation contracts. The stride-one
path increments the next position directly. Against this census the
1/256 sample reduced instructions by 33.02%. Increasing the stride
to 1,024 saved only another 0.44%. Counting every reached entry still
costs work. This exercise excludes evaluating any Agda closures.

## What survives the earlier rules

Use the [fixed Woset Simulation prefix](../2026_12_15_residual_admission/README.md#compare-the-whole-prefix).
Price a direct fusion at five units saved, a miss at one spent, and
each nonempty inspection or restart at 32 spent. Keep the 1,024-entry
local windows and 177-hit threshold. The census reproduced all the
previous totals, including the 75 restarts when transport became active.

| Earlier rules | Starts | Reached | Census hits | Probes | Probe hits | Low | High | Advice |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Off | 99 | 4,932,706 | 1,356,354 | 19,269 | 5,226 | 1,328,128 | 1,347,682 | Try |
| Glue and transport | 174 | 3,212,150 | 466,337 | 12,547 | 1,789 | 440,832 | 475,510 | Withhold |

The last five columns use stride 256 and seed zero. Withholding the
candidate and sampling still needs the initial observations to learn
the shape. The number of calls through the outer filter to the guarded
reader fell from 1,398,404 to 6,113 with earlier rules off and from
505,558 to 3,310 with them on. These include training. A scheduled
dispatch rejected by a cheap filter contributes to probes without
invoking the reader.

All [sample positions](positions.csv) reproduced the census decision
at the given prices. This includes five seeds at stride 256, one at
64 and two at 1,024 for both settings. In the first row above the
census lies above both projections. In the second configuration seed
17 gives 439,296 to 443,254 hits, again below the census. Agreement
does not bound the true count. Prices near break-even can still
lead to incorrect advice.

## Measure the whole prefix

The [runs](runs.csv) use the same release executable within each
series. The table shows medians of three fresh processes from the
final series. The last column compares `both` against `local`, and
every other mode against `disabled`. Earlier hooks are off or both
Glue and transport are active.

| Earlier hooks | Mode | Instructions | Allocated bytes | Peak RSS bytes | Instruction change |
| --- | --- | ---: | ---: | ---: | ---: |
| Off | disabled | 173,950,241,602 | 28,608,083,488 | 465,108,992 | — |
| Off | sparse | 174,260,813,932 | 28,606,257,136 | 467,206,144 | +0.179% |
| Off | census | 173,173,985,855 | 28,130,660,272 | 463,634,432 | -0.446% |
| Off | local | 173,132,127,296 | 28,145,479,688 | 454,180,864 | -0.470% |
| Off | both | 173,267,796,317 | 28,145,432,904 | 458,801,152 | +0.078% |
| Off | always | 173,041,730,727 | 28,130,653,904 | 464,289,792 | -0.522% |
| Glue and transport | disabled | 160,139,874,267 | 25,553,538,032 | 464,060,416 | — |
| Glue and transport | sparse | 160,493,902,592 | 25,552,931,048 | 450,117,632 | +0.221% |
| Glue and transport | census | 160,620,508,708 | 25,389,410,152 | 458,113,024 | +0.300% |
| Glue and transport | local | 160,453,590,801 | 25,448,221,760 | 470,974,464 | +0.196% |
| Glue and transport | both | 160,501,135,085 | 25,447,986,040 | 478,167,040 | +0.030% |
| Glue and transport | always | 160,699,098,369 | 25,389,183,744 | 460,816,384 | +0.349% |

When already running a local trial, attaching the stream changed
instructions by +0.078% and +0.030%. The pilot saw +0.066% and
−0.026%. These changes are small relative to process variation.
For an initially withheld rule, collecting alone raised instructions by
0.179% and 0.221% over disabled. Without earlier rules, even the census
cost fewer total instructions than sparse probing because successful
fusions avoid substantial allocation. Prefer collecting on a needed
trial. Keep collection disabled when a comparable future check is
unlikely. Savings from avoiding an entire additional pass are separate
from the cost of the current check.

Every prefix here deliberately stopped after installation 68856 at
origin 11459 with 64,459 solutions, 68,888 metas and 32 pending entries.
All spent 91,971,589 logical steps and returned exit 3. Only use these
observations for offline comparison of this fixed prefix. Never publish
an interrupted check as a completed history or a successful judgment.

## Verification

The [audit](audit.csv) re-runs ordinary conversion on every fusion
in audit mode. It compares fuel, depth, replay, pending list identity,
solution and meta counts, and both activation counters. All comparisons
agreed. The sampled local trial kept the same 41 or 35 profiles as
the original local policy and dropped the same number, 34 or 40.
It fused 142 or 682 more times, respectively, to sample the suffix.
The sampled totals matched probing with local trials withheld.

After updating the frontend to `d2423d8f`, the disabled, census and
two audited configurations again reached the same installation, now
after 91,843,964 steps. The new census counted six fewer starts and
745 fewer dispatches in each setting. The new streams again agreed
on try with earlier rules off and withhold with them on. Replayed
fusions during local trials numbered 1,314,402 and 299,907. This is
an integration check. Keep these populations separate from the fixed
prefix measurements.

Three [completed controls](controls.csv) ran on the fixed frontend
with Glue and transport. Woset, Subst and Hexagon each returned 0
and identical stdout in disabled, local, sparse and combined modes.
On Hexagon, combined recording added 632 allocated bytes against local.
The other two showed no allocation delta. There was one run per mode.

## Reproduction

Use the pinned OxCaml 5.4.0+ox toolchain. Build the fixture from this
checkout. Use a fresh process for every stride in collector.csv.

```sh
dir=.x/bench/history/2026_12_15_sampled_history
dune build --profile release "$dir/sample_cost.exe"
/usr/bin/time -lp "_build/default/$dir/sample_cost.exe" 256
```

Follow the [residual trial](../2026_12_15_residual_admission/README.md#reproduction)
through `residual.patch` on the `fc4db09c` archive with the Cubical
`f92da774` checkout. Use `agda-oxide/jit/eval` from `d2423d8f`
and apply [sample.patch](sample.patch) on top of the residual driver.
Omit the separate holdout and forecast patches. The driver stores one
stream on the worker state, resetting it on a fork. All process hooks
and output in the patch are confined to the disposable benchmark copy.

```sh
dune build --root . --profile release -j 3 agda-oxide/bin/ag2o.exe
CUT=64459 TRIAL=peak FAMILY=on RESIDUAL=on WIDTH=1024 SAVING=5 SETUP=32 \
STRIDE=256 SEED=0 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe \
  check --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

| Mode | FAMILY | RESIDUAL | STRIDE |
| --- | --- | --- | ---: |
| disabled | off | off | 0 |
| always | on | off | 0 |
| local | on | on | 0 |
| census | on | off | 1 |
| sparse | on | off | 256 |
| both | on | on | 256 |

Set `TRIAL=off` to remove both earlier hooks. The two series for
different hook settings ran concurrently, with order recorded within
each setting. Use the last `stats` field for allocated bytes and
`/usr/bin/time -lp` for instructions and peak RSS. Use `CUT=0` and
the listed root paths under `Cubical/` for the completed controls.
Use `FAMILY=count` or `audit` separately from measuring instructions.
The `sample` row runs from stride through advice in positions.csv.
The local column selects RESIDUAL. The last three columns come from
the `family` row, starting at the third counter. The first two gate
fields are width and threshold. The following five give the trial
counts in audit.csv. Blank fields indicate inactive counters.

For the [pilot](pilot_collector.csv), also apply [pilot.patch](pilot.patch)
to the EvalJIT directory. The pilot computed the full schedule even
for a census and checked the initial start on every entry. The final
version reduced collector instructions by 38.45% at stride one and
6.93% at 256. The position sweep used the pilot. The final seed-zero
runs reproduced the counters at strides one and 256.

For the integration rows, use the final driver, replace
`agda-oxide/semantics/elab` and `agda-oxide/syntax/parse` with the
directories from `d2423d8f`. For each of `term.ml` and `unify.ml`
under `agda-oxide/semantics/core`, use `git merge-file` with the
instrumented file, the file from `6c245808` as base and the file
from `d2423d8f` as the other side. Rebuild before rerunning.
