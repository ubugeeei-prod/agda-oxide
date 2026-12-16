# Discard unused calls and levels inside a field projection

[Decision](../../../decisions/2203_live_inputs.md) ·
[Runs](runs.csv) · [Leaf profile](leaves.csv) · [Events](events.csv) ·
[Previous trial](../2026_12_16_projection_inputs/README.md)

## What is still evaluated?

Keep the projection rule enabled in inspections selected by the
existing Glue path. Profile only the leaves the rule still evaluates.
On the 100M Woset Simulation prefix, 2,488,576 such leaves used 4,556
semantic steps. All charges came from 268 of 491 lambdas returning an
application. The other 223 have the same body shape and spent no steps.
Keep ordinary application for all 491. A zero charge on one visit does
not justify skipping the next visit.

The other function bodies select a variable (1,973,378) or construct
another lambda (695). The 95,082 unary and 418,930 binary applications
of definitions were level operations. The [new schedules](../../../../agda-oxide/jit/eval/README.md#discard-the-result-of-a-live-call)
inspect the current closures, primitive definitions and ready operands.
They preserve reads, depth failures and all charged work. In particular,
some binary operations take the ordinary path even though their charge
was zero here.

| Simulation | Field hits | Paired calls | Paired maxima | Group guard misses | Ordinary applications | Ordinary maxima |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 100M | 1,705,293 | 986,587 | 160,699 | 1,920 | 491 | 2,610 |
| 600M | 12,188,744 | 7,406,382 | 1,068,827 | 12,797 | 2,831 | 14,670 |

Each successful pair replaces two operations. A group miss executes
the individual rules in order and already contributes to their counts.
Add the eight single-operation columns in [events.csv](events.csv)
to twice the pair counts. At 100M, 2,485,475 of 2,488,576 operations
avoided ordinary computation. At 600M, 18,216,959 of 18,234,460 did.
A capture can still require a read. No semantic step is discounted.

## Process costs

Use three fresh processes per main arm at 100M and one per arm at
600M. Take medians independently. Include imports, preparation, guards
and misses. Exclude all profiling and audit runs. The `compare` binary
switches just the residual operations with `LIVE`. The projection hook,
earlier rules and trigger stay active in every arm.

| Simulation | LIVE | Retired instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | base | 169,441,646,926 | 26,038,574,904 | 484,671,488 |
| 100M | on | 168,825,585,665 | 25,961,692,800 | 478,314,496 |
| 600M | base | 982,720,786,281 | 159,713,614,744 | 1,746,911,232 |
| 600M | on | 977,322,467,934 | 159,202,883,520 | 1,759,297,536 |

Instructions fell 0.36% and 0.55%, allocation fell 0.30% and 0.32%,
and peak RSS changed by −1.31% and +0.71%. At 100M the individual
`calls`, `levels` and `both` runs saved 0.20%, 0.09% and 0.26% of
instructions against the same baseline. Each of these three uses a
single process with grouping off. Calls alone saved 50,040 bytes,
levels alone 76,849,360 bytes. The extra grouping in `on` mainly
reduces instructions.

Check the direction independently by building the old and new modules
without the `LIVE` switch. Compare `final` with `base`. Each completed
control uses one pair. The small change on Nat with no hits gives a
sense of the variation between builds.

| Input | Instructions | Allocated bytes | Peak RSS |
| --- | ---: | ---: | ---: |
| Simulation 100M | −0.279% | −0.295% | −1.850% |
| Simulation 600M | −0.484% | −0.320% | +0.773% |
| Hexagon | −0.043% | −0.004% | −0.427% |
| Sn | −0.050% | −0.007% | +0.095% |
| Nat | −0.065% | 0% | +0.049% |

Repeat the switch with the checker changes through `43d16158` in
`combined`. One 100M pair used 0.47% fewer instructions and 0.30%
fewer allocated bytes. One Hexagon pair used 0.11% fewer instructions.
Keep these pairs separate since the checker changes the workload.

## Equivalence checks

All 40 runs agreed on stdout, exit status, earlier rule counters and
the stop tuple within each checker revision, input and limit. Hexagon,
Sn and Nat completed with exit 0. Both Simulation prefixes exhausted
their checking budget with exit 3. At 100M the final
`(origin, solved, metas, pending)` was `11570 64475 68889 33` on the
fixed checker and `11570 64461 68875 33` on the updated checker.
At 600M it was `11452 64499 68889 0`. Neither prefix is a successful
check of Simulation.

On the short prefix and completed inputs the private audit sampled
every 997th eligible visit starting at the first. All 1,722 sampled hits
matched ordinary replay with the hook disabled on a snapshot. It
compares the result, fuel, depth, depth mark and both observer flags.
All 345 sampled declines left those counters and flags unchanged.
The updated 100M audit matched 1,697 hits and 349 declines.
The [native tests](../../../../agda-oxide/jit/eval/projection_inputs_test.ml)
also exercise failure paths. The [schedule proof](../../../../agda-oxide/jit/eval/projection_inputs.agda)
assumes the input classifications and slot conditions.

## Reproduce

Use the toolchain, Cubical revision and disposable tree from the
[projection trial](../2026_12_16_projection_inputs/README.md#reproduce).
Start with that trial's `base`, including the corrected driver, segment
and route patches. Use the four Glue files at `8311180b`. From the
checkout root set up this trial's `base` as follows. Keep `TREE`
outside the checkout and use absolute paths for `TREE` and `UPSTREAM`.

```sh
PREV="$PWD/.x/bench/history/2026_12_16_projection_inputs"
HERE="$PWD/.x/bench/history/2026_12_16_live_inputs"
LIB=agda-oxide/jit/eval
for file in projection_inputs.ml projection_inputs.mli
do
  git show "8311180b:$LIB/$file" > "$TREE/$LIB/$file"
done
(cd "$TREE" && git apply --no-index -p1 "$PREV/driver.patch" &&
  git apply --no-index -p1 "$PREV/shared.patch" &&
  git apply --no-index -p1 "$PREV/trigger.patch")
git diff 68532420 8311180b -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

* For `profile` add [profile.patch](profile.patch) to `base`. The
  `leaves` line has three blocks of 20 counts indexed by tag for
  executions, total steps and executions with zero steps. Omit empty
  tags from the CSV.
* For `final` replace only `projection_inputs.ml` and
  `projection_inputs.mli` in `base` with the files at `43d16158`.
* For `compare` add [compare.patch](compare.patch) to `final`.
  `LIVE=count` records the eleven trailing event columns for `on`.
* For `combined` apply `git diff 8311180b 43d16158 -- agda-oxide/semantics`
  to `compare` as above.

Build and run each variant as in the previous trial with `TRIGGER=path`.
Use the input, step limit, `SEG`, `DROP` and `LIVE` from [runs.csv](runs.csv),
leaving empty flags unset. For `SEG=census` use `LEFT=count BOUNDS=count`.
Read the allocation counter from `stats` and use `/usr/bin/time -lp`
for retired instructions and peak RSS. All driver patches and their
environment switches are confined to disposable builds.
