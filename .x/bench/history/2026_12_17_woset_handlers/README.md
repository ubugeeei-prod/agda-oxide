# Woset solution handlers and projected faces

[Decision 2381](../../../decisions/2381_woset_handlers.md) covers the
production changes. Use the pinned OxCaml 5.4.0+ox release compiler,
macOS arm64, one checking job and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Each process starts fresh.
Report module steps, cumulative allocated bytes, process peak RSS and
retired instructions. Do not count a diagnostic stop as a successful
module check.

## Revisions

The original measurements start at `9cd7b0470`. In that tree apply
the [endpoint trial](endpoint.patch) for `fixed`, then the production
diff of the paired-handler commit for `paired`, then the projected-face
commit for `current`. The trial represents a competing solution for
the problem fixed independently by
[2378](../../../decisions/2378_ordinary_interval_arguments.md).
It is absent from the integrated evaluator. The intermediate `merged`
comparison adds the two production changes in `9cd7b0470..01de7e085`
to `current`.

## Integration on main

`stock` is `91fd6c048`, including the independent endpoint fix.
`final` labels the immediate selection trial with the production diffs
of `99b63cf91` and `78745c6ad` applied to that base. `guarded` adds
the threshold from `f8fe1698f`. The intervening updates through
`1e24899c1` affect documentation only. The
[controls](controls.csv) use clean builds except for the four polynomial probes
identified below. The five completed roots have identical summaries on both versions. With the assignment probe only, `trunkbase600` used
99,521,199 remaining steps after assignment 65,500 without completing
the next one. The paired reader still needs only 5,022 steps. All 211
samples through that assignment count match in the non-cost fields.

For the merged-head check, add the same three production changes to
`ed1f39d9a` (`combined850`). The return from assignment 65,500 to
65,501 still takes 5,022 steps. The assignment probe reports the
natural limit at 65,527 assignments, 69,923 metas and eight pending
constraints after 850 million steps. This check includes upstream's
new constructor pruning and endpoint re-entry guard. The final
line-limit edit only shortens a source comment.

Uninstrumented `stock` and `final` processes use 1,149,899,722,694 and
1,145,317,249,937 instructions at a fixed 600 million module steps.
Peak RSS rises from 937,017,344 to 951,369,728 bytes. At equal output,
changes in retired instructions on the five controls range from −0.43%
to +0.80%. The polynomial control shows a reproducible peak RSS increase.

### Admission in short comparisons

Median peak RSS across three polynomial checks rises from 1,120,026,624
bytes on `stock` to 1,348,599,808 on `final`. With only the handlers
(`justpair`) it is 1,116,028,928 on a single run. In separate
instrumented runs (`trunkbasepoly`, `trunkbeforepoly`, `trunkafterpoly`,
`trunkfinalpoly`) cumulative allocated bytes are 29,456,876,360,
29,456,876,368, 29,445,606,400 and 29,445,606,400. These include the
assignment probe and, for the middle two, the return probe. They do not
establish a cause for the change in peak RSS.

Apply the [post-solve guard](short.patch) to `final`, then the
[half-delay](half.patch) and [shorter advance](delay.patch) patches in
sequence. On the polynomial check, allowing early selection only after
a solve lowers peak RSS to 1,194,328,064 and 1,194,426,368 bytes. Waiting
for half the initial 4,096 steps gives 1,115,979,776. Advancing the
capture threshold by only 256 steps gives 1,126,219,776. Keep the
half-delay, with safe subtraction on the remaining fuel. The resulting
`guarded` median is 1,116,012,544 bytes. Hexagon instruction count is
80,835,872,644, within 0.03% of `stock`. All five completed outputs
match. One process per control except the repeated polynomial and
original median comparisons limits conclusions about small changes.

The retained selector still saves 84,740,758 steps between assignment
65,527 and the third return. Run `through700` on `guarded` with the
same two probes as `trunkbefore700`. These are the primary results.
The non-cost fields match at all 238 sampled assignments and all
three returns.

| Metric | Paired handlers | Retained selector | Reduction |
| --- | ---: | ---: | ---: |
| Steps from assignment 65,527 to third return | 137,218,023 | 52,477,265 | 61.76% |
| Allocated bytes over that interval | 13,043,220,040 | 5,151,630,632 | 60.50% |
| Module steps through the return | 637,781,052 | 553,040,294 | 13.29% |
| Process instructions through the return | 1,201,512,854,719 | 1,111,669,622,772 | 7.48% |
| Process peak RSS in bytes | 988,905,472 | 940,605,440 | 4.88% |

The alternative without a delay after a solve (`shorter700` on
`short`) uses the same steps to these returns. The uninstrumented
600 million step check on `guarded` uses 1,147,400,415,818 instructions
and 940,376,064 bytes peak RSS. Its stopping point differs from stock.

### Trial without the delay

Repeat the comparison at 700 million steps with the two probes below.
`trunkbefore700` includes only the paired handlers on this base and
`trunkafter700` includes the same early selection as `final`. All 238 sampled assignment
records match except for fuel and allocated bytes. The corresponding
[three returns](returns.csv) agree in map hash, input hash, depth,
origin, solved and total meta counts, pending constraints and
retractions. Both stop after the return at level 17.

| Metric | Paired handlers | Immediate selection | Reduction |
| --- | ---: | ---: | ---: |
| Steps from assignment 65,527 to third return | 137,218,023 | 52,477,265 | 61.76% |
| Allocated bytes over that interval | 13,043,220,040 | 5,151,630,632 | 60.50% |
| Module steps through the return | 637,781,052 | 549,624,005 | 13.82% |
| Process instructions through the return | 1,201,512,854,719 | 1,106,719,280,502 | 7.89% |
| Process peak RSS in bytes | 988,905,472 | 952,991,744 | 3.63% |

The following sections give the original measurements and isolate the
individual decisions on the earlier revision.

## Earlier investigation on 9cd7b0470

### Assign a dependent sum

On `fixed`, the [unwinding probe](readback.patch) identifies the
path to a four-binder handler under the blocked quotient recursor.
Quotation exposes a transported proof of a dependent pair path.
[Closing Glue components directly](lines.patch) on the original
`9cd7b0470` removed both large reads at the original limit but still
exhausted 600 million steps with 65,500 assignments. Recover the
two small handlers before opening the proof instead.

With [the assignment probe](probe.patch) the first 211 sampled
[assignment records](assignments.csv) agree through 65,500 including
the rolling hash, pending count and retractions. This sampling starts
at 65,100. It cannot establish semantic equality of all solutions.
At the last shared assignment both have 96,019,893 steps left.
`fixed` exhausted the rest without solving meta 69,898.
`paired` used 5,022 steps and 2,246,688 allocated bytes to install
it, reaching 65,527 assignments at the same 600 million step limit.
The larger workload increased process instructions by 0.84% and
peak RSS by 4.48% on the uninstrumented build.

### Compare through the same return

The next work is in `unify_glue` at origin 15,690, comparing the two
projections on both endpoints. The [return probe](returns.patch)
stops after the comparison at level 17. At all three returns the map
and input hashes, depth, 65,527 assignments, 69,923 metas, eight
pending constraints and 4,332 retractions agree. All 238 assignment
samples agree apart from fuel and allocated bytes. These are matched
intermediate checks. Neither run finishes the module.

| Metric | paired | current | Reduction |
| --- | ---: | ---: | ---: |
| Steps from assignment 65,527 to third return | 137,242,239 | 52,485,153 | 61.76% |
| Allocated bytes over that interval | 13,049,613,064 | 5,153,713,064 | 60.51% |
| Module steps through the return | 641,306,614 | 553,116,027 | 13.75% |
| Process instructions through the return | 1,201,216,827,213 | 1,107,578,391,734 | 7.80% |
| Process peak RSS in bytes | 1,018,249,216 | 948,092,928 | 6.89% |

[Returns](returns.csv) record the cumulative counters. Read the process
counters only once per run. The 3,433,501 steps saved before assignment
65,527 are outside the first row. At a fixed 850 million step budget
both still stopped at this assignment count. Four successive large
quotation markers after the comparison agree in origin, count, depth,
level and hash. Each occurs 88,190,587 steps earlier. See
[budget runs](budgets.csv).

### Face trials

Apply [face diagnostics](faces.patch) to the instrumented `paired`
tree. Add the following patches cumulatively for the other rows of
[face trials](face_trials.csv). These runs have the natural 600 million
step limit. Use the common marker of 131,072 reads at depth 79, level
33 and value hash 563738861 when present.

* The unchanged selector quotes the full union on both sides. The
  scope opened at 65,526 solutions. The conversion now has 65,527.
  Sixteen completed reads take 77,744,492 steps before the budget runs
  out in the third comparison.
* [Allow selection after a solve](selection.patch) but keep the delay.
  The first field of the first comparison costs 4,876,394 steps on
  one side. The following field read on the opposite side costs 806.
  All 24 reads complete in 46,204,182 quotation steps.
* [Select a captured branch immediately](early.patch). The same first
  read now costs 806 steps. The left second field becomes more expensive
  on one side, from 4,876,394 to 6,096,860. All 24 reads together cost
  31,617,090 steps. Retain this selection with the additional delay described above.
* [Restrict the chosen environment directly](nested.patch). This
  removes all 24 reads but delays the next marker by 1,398,147 steps
  and increases total allocation by 526,681,000 bytes. Reject it.

## Late bound walks

On `merged` with the assignment and [stack probes](stack.patch),
the first 238 assignment samples and all ten large quotation markers
agree with `branch850` including remaining steps. All 31
[stack samples](stacks.csv) include both `unify_lambdas` and a
free-level traversal. Thirty include function transport, 19 include
closing a component and 17 include opening a record line. These counts
overlap. The sample period is ten million steps after the remaining
budget falls below 305 million.

[Borrow a fresh bound table per lambda body](openings.patch) when the
enclosing table is stale. At the 262,144-visit marker with hash
919321560, remaining steps rise from 177,066,749 to 293,918,899.
Both builds still exhaust 850 million steps with 65,527 assignments.
Cumulative allocation rises from 170,282,421,088 to 205,530,153,200
bytes. Keep this experiment out of production.

## Uninstrumented runs

All completed controls have byte-identical summaries. Entries below
report median retired instructions across three runs per version for
the original comparison. The last column compares `fixed` with
`current`. The copy and selector make little difference on these
checks. Hexagon uses 0.75% more instructions, while median peak RSS
drops from 883,064,832 to 862,617,600 bytes. Include both costs.

| Root below Cubical | Definitions | fixed | paired | current | Change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data/Nat/Root | 87 | 18,968,022,397 | 18,958,460,046 | 18,968,286,677 | +0.001% |
| HITs/Sn/Multiplication | 113 | 53,719,152,792 | 53,699,049,729 | 53,678,690,476 | −0.08% |
| HITs/SmashProduct/Hexagon | 33 | 80,839,500,949 | 80,802,436,777 | 81,443,599,098 | +0.75% |

The CSV uses `nat`, `sn`, `hex` respectively, `join` for
HITs/Join/Properties (120 definitions), `poly` for
Algebra/Polynomials/UnivariateList/Base (92) and `sim` for
Relation/Binary/Order/Woset/Simulation. The additional runs are single measurements unless noted above. The baseline is
`9cd7b0470`. Exit 3 records resource exhaustion. At a fixed 600 million
steps, `fixed`, `paired` and `current` retire 1,148,369,390,588,
1,158,032,789,852 and 1,143,900,027,423 instructions respectively.
These incomplete runs have different stopping points.

## Replay

Set `UPSTREAM` to the Cubical checkout. Build each variant separately.
Use the uninstrumented builds for [controls](controls.csv). For
[budgets](budgets.csv) apply the assignment probe, then add the return
probe for every 700 million run. The prefixes `fixed`, `pair`,
`branch`, `before` and `after` mean fixed, paired, current, paired
and current, respectively. Use the same probes at the indicated
budget for the integrated runs. `trunkfinal850` is the immediate
selection trial and `combined850` uses the retained rule. The numeric suffix is the step budget in
millions. Set `SOLVE23=65528` for the 850 million runs and 66000
otherwise. No quotation cap was reached. The probe would abort a
single shared quotation at 1,048,576 visits.

```sh
dune build --profile release -j 4 agda-oxide/bin/ag2o.exe
SOLVE23=66000 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 700000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

To locate the Join failure on the original tree apply the assignment
probe and [depth sample](depth.patch). Use 100 million steps and
`Cubical/HITs/Join/Properties.agda`. Set no assignment stop for that
check. The same depth failure persisted at 600 million steps in each
of the two clients.
