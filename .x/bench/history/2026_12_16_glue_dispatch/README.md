# Route nested openings from the existing Glue dispatch

[Decision](../../../decisions/2182_glue_dispatch.md) · [Runs](runs.csv) ·
[Entry census](sources.csv) · [Previous experiment](../2026_12_16_glue_segments/README.md)

## Where the candidates came from

Use the previous Simulation prefixes and completed controls, including
imports, with the preceding EvalJIT rules enabled. The old driver
checked the family at two entrances. The zero-extent Glue hook ran
after a record-line miss, a fresh bound and a miss on the installed
plans. The general record-line hook also ran inside the evaluations
performed by the first hook.

In the old driver, observation is active at the first entrance.
The general hook has either tainted an enclosing observation or
entered while idle. Split visits by this state for the census only.
On Simulation at 600M the active, nested and idle entrances performed
460,995, 161,378 and 1,167,459 shape tests. All 78,550 nested
candidates used identity consumers. Every fusion used a projection
at the active entrance. The shorter prefix had the same split, with
12,325 nested candidates. The new driver routes by control flow.
A mutable observation flag is never evidence for a reduction.

First remove the general record-line hook (`miss`). Then use
`Glue.dispatch` to forward the argument that distinguishes direct
from computed paths. Only misses with such an argument can reach
`Glue_opening.projected_candidate`. This second change reduces
the shape tests at 600M from 460,995 to 32,876, with exactly the
same 15,809 eligible visits as `miss`. The fixed pattern inspects
the projections and variable operands. The experiment still checks
the live family, primitive, receiver, consumer, scopes and slots.

| Input | Old shape tests | Routed tests | Old candidates | Routed candidates | Fusions in both |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simulation 100M | 295,021 | 5,234 | 14,845 | 2,520 | 2,369 |
| Simulation 600M | 1,789,832 | 32,876 | 94,359 | 15,809 | 15,526 |
| Hexagon | 712,506 | 199 | 425 | 75 | 68 |
| Sn/Multiplication | 815,339 | 292 | 635 | 110 | 103 |
| Nat/Root | 6,689 | 15 | 4 | 4 | 0 |

These are actual predicate invocations. The old predicate checks
the whole wrapper and the new one receives the path argument.
The per-call bound remains constant. None of these counts includes
bypassed work as an additional saving by the segment.

## Why the forecast changes

For the [residual price](../../../decisions/1448_residual_admission.md)
the balance is `6 × fusions − candidates − 32 × starts`. The 52 and
96 starts on the two Simulation prefixes are unchanged. Balance
moves from −2,295 to +10,030 and from −4,275 to +74,275. The
completed controls score +173, +348 and −132. An absent offer is
zero in the CSV. The local trial on the long prefix kept one scope
after two 1,024-visit windows and dropped none. The other scopes did
not reach a final decision. The uncensored audit supplies the forecast.

Use the result to decide whether to try the rule. These units have
no calibration to the complexity of the two projections and the
nested calls. At 600M there are 15,526 fusions in roughly a trillion
process instructions. Both field evaluations, all nested calls,
their bound writes and the fuel charge remain live.

## Whole-process comparison

Run the same `route` executable with `SEG=off` and `SEG=on`. Both
use the new dispatch. Disable diagnostics for the secondary rule.
Compare fresh-process medians of three per arm at 100M, one pair
elsewhere. Report retired instructions, GC allocation and peak RSS
separately. This comparison includes all setup and the earlier rules.

| Simulation | Rule | Instructions | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| 100M | Off | 175,475,215,484 | 27,247,562,272 | 484,687,872 |
| 100M | On | 175,522,632,322 | 27,246,681,144 | 487,030,784 |
| 600M | Off | 1,009,808,651,354 | 165,613,553,688 | 1,694,121,984 |
| 600M | On | 1,011,558,353,330 | 165,607,734,200 | 1,704,116,224 |

Allocation drops by 881,128 and 5,819,488 bytes. Instructions rise
0.0270% and 0.1733% respectively.
The controls change instructions by +0.0324% on Hexagon, +0.0058% on
Sn and −0.0140% on Nat, including a change on a zero-fusion input.
There is no evidence for enabling this reduction by default.

The old and routed trial each saved 881,128 allocated bytes against
their respective disabled arm at 100M. Routing removes lookups.
The allocation saving comes from the existing fusion.

The first integration passed an optional line callback on every
miss (`pass`). This added about 1.1 MB on the short prefix even with
the trial off. Passing a required argument (`plain`) removed the
extra allocation. Its instruction changes were +0.0518% at 100M
and +0.0312% at 600M. The final driver calls the unmodified public
`Glue.observe` as a fallback. It never needs a new callback in
the core evaluator or in the library API.

## Checks

A successful segment completes the opening and bypasses installation
by the earlier observer. Count such returns with an untainted
observation in `stable_hits`. There were none. On a decline, call the
ordinary observer exactly once. The earlier Glue hit counts remained
167,137 at 100M and 1,097,328 at 600M on the controlled revision.

The audit replays each segment using the ordinary evaluator with a
fresh evaluation cache, copied line and bound tables, and no recursive
segment. It checks the previous experiment's results and state plus
the maximum depth mark. The 2,417 and 15,618 Simulation entries
matched, as did the 69 and 104 entries on Hexagon and Sn. Counts for
600M include the shorter prefix. The limits build repeated six fuel
or depth failures and three guard declines at 32 fusions per input
on Simulation, Hexagon and Sn. All 576 failures matched and all 288
declines left fuel and depth unchanged. The checks exercise specific
TrustedEval runs, without a refinement claim.

## Integration with the current evaluator

During integration, the unmodified `e3161744` failed the Glue opening
and fibre-centre tests. The endpoint checker introduced by `ff9dce7f`
charges each join. An installed plan admits exactly the single literal
join, so `68532420` spends one tick after the opening cost and before
entering the transport frame. That change alone restored all 15
existing cases. The `recent` rows at `d9d1cce7` predate the fix and
have an incorrect earlier-rule charge. Exclude them from comparisons.

Repeat the entrance census (`current_sources`) and routed experiment
(`current`) on `68532420`. Keep both arms on the same endpoint charge.
Counts change from the historical run because work before the cutoff
has changed. Compare only within each revision.

| Simulation | Old tests | Routed tests | Old candidates | Routed candidates | Fusions in both | Old balance | New balance |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 100M | 294,110 | 5,224 | 14,815 | 2,515 | 2,364 | −2,295 | +10,005 |
| 600M | 1,783,576 | 32,759 | 94,029 | 15,754 | 15,471 | −4,275 | +74,000 |

All 2,412 and 15,563 entries match ordinary replay. On the short
prefix a single pair spends 0.0661% more instructions with the
secondary rule and allocates 879,264 fewer bytes. At 600M a
single pair with the same dispatch in both arms changes instructions
from 1,007,104,517,161 to 1,007,734,517,771 (+0.0626%) and saves
5,799,048 allocated bytes (−0.0035%). Peak RSS rises from
1,705,656,320 to 1,721,565,184 bytes. These pairs compare running
the secondary rule with declining it. They do not isolate the cost
of the selector from other work in the process.

The completed controls match stdout byte for byte across runs.
Simulation exhausts the step budget with exit 3. In all usable arms
its final (origin, solved, metas, pending) is `11570 64475 68889 33`
at 100M and `11452 64499 68889 0` at 600M. Neither stop establishes
that the file checks successfully.

## Reproduction

Use the pinned OxCaml 5.4.0+ox compiler on macOS arm64, Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM` and a
fresh empty `TREE` outside the repository. The following prepares
`route`. Use the revision containing this report for the four EvalJIT
source files, the previous driver for its earlier rules, and the
same shared table as in the original experiment.

```sh
OLD="$PWD/.x/bench/history/2026_12_16_glue_segments"
NEW="$PWD/.x/bench/history/2026_12_16_glue_dispatch"
git archive 1eb1a35f | tar -x -C "$TREE"
FILE=agda-oxide/semantics/core/eval/eval_limits.ml
git show "aaf14b72:$FILE" > "$TREE/$FILE"
(cd "$TREE" && git apply --no-index -p1 "$OLD/driver.patch")
LIB=agda-oxide/jit/eval
cp "$LIB/glue.ml" "$LIB/glue.mli" "$LIB/glue_opening.ml" \
  "$LIB/glue_opening.mli" "$TREE/$LIB/"
cd "$TREE"
git apply --no-index -p1 -R "$NEW/endpoint.patch"
git apply --no-index -p1 "$OLD/segment.patch"
git apply --no-index -p1 "$NEW/route.patch"
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
SEG=on TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0 \
  PAIR=1 READBACK=on PATHS=off LEFT=on BOUNDS=on CUT=0 \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

- For `limits` add [limits.patch](limits.patch) after [route.patch](route.patch).
  Only the last `end` on Simulation is the process stop.
- For `recent` start from `d9d1cce7` with its own shared table.
  In the previous driver patch change the context line
  `project_transported_path engine st face line` to
  `project_transported_path engine st size face line` before applying.
  Follow the remaining `route` steps. Both these historical builds
  reverse [endpoint.patch](endpoint.patch) to reproduce their precise
  driver version. The older evaluator did not charge the join. The
  `recent` evaluator did, so discard that build as a baseline.
- For `current` start at `68532420` with the updated driver context
  as for `recent`. Keep the endpoint charge. For `current_sources`,
  skip the four-file copy and the route patch and add sources.patch
  after segment.patch.
- For `prior` omit the four-file copy, reverse patch and route patch. Apply
  [sources.patch](sources.patch) to that build for `sources`, or
  [miss.patch](miss.patch) for `miss`. Add [optional.patch](optional.patch)
  to `miss` for `pass` and [required.patch](required.patch) to `pass`
  for `plain`. Each build uses a separate tree.

Use the environment and step limit in each CSV row. Paths are relative
to `Cubical/` without the extension. Read allocation from the last
`stats` field. `route` prints the number of path hints inspected and
the stable hit count. `residual` prints starts through offer. The
source census separates total tests (`all`) from candidate counts by
consumer. Empty cells indicate unmeasured fields. All trial patches
belong only in disposable builds.
