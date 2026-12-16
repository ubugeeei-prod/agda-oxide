# Project a path before building the lambda environment

[Decision](../../../decisions/2226_projection_tails.md) ·
[Runs](runs.csv) · [Dispatch and audit](events.csv) ·
[Environment locality](locality.csv) · [Previous trial](../2026_12_16_projection_guards/README.md)

## Find the recurrent part

Keep the existing projected Glue path trigger, two recent field slots
and earlier specializations. At 600M the previous experiment never saw
a whole environment repeated on consecutive hits of the same plan. In
the [new probe](meter.patch), 7,228,723 of 7,234,476 such revisits
to adjacent calls shared seven of eight cells. Each rebuilt exactly
one. Those tails account for 50,601,061 readiness checks. Both functions
were in the shared tail. On those revisits their variable bodies
selected captures at a summed distance of 115,658,974 slots.

First try remembering the tail after successfully reading the two
captures. In the [pilot](pilot.patch) at 100M, weak references authorized
963,074 reuses with 272 changes and no observed collections. The median
of three processes used 0.135% fewer instructions than `TAIL=off` but
allocated 15,544,304 more bytes. A strong reference saved 0.194% but
could keep a dependency graph alive per slot. Neither is in the library.

Instead, [trace the producer](vdef.patch) in a single-worker build.
The lambda has a fresh interval point, projects a field and supplies a
path application as its record. A common path function is `refl`.
Examine the actual case tree and argument cells on each visit.
No symbol name or previously selected record authorizes a hit.

| Simulation | Adjacent calls | Matching lambda head | Global paths | Selector returns this record | Early projections |
| --- | ---: | ---: | ---: | ---: | ---: |
| 100M | 966,250 | 966,250 | 966,060 | 965,792 | 952,660 |
| 600M | 7,253,024 | 7,253,024 | 7,250,162 | 7,248,697 | 7,155,586 |

The last column comes from the candidate. It also needs a recent
prepared plan, both ready closures, the guarded primitives and the
correct level operands. The probes count earlier field hits before
installing the new hook. Do not sum these columns.

## Move the entry earlier

* `live` intercepts the path eliminator's lambda branch. At 100M this
  catches 398,245 calls. `body` starts after lambda entry and before
  binding the point. It catches 952,660, even when other operations
  instantiate the same kind of lambda. Both still run the level maximum.
* `solid` requires two bare rigid levels and gets zero hits. The
  [level probe](levels.patch) in `body` finds 952,660 pairs of singleton
  levels containing bare rigids. Every maximum costs zero steps.
  The level wrappers are distinct. Checking physical identity of their
  atoms with `Rigid_level.holds` covers all of them.
* `candidate` retains this last guard and no tail. The same 952,660
  calls now avoid about 544 allocated bytes each, including 72 for the
  level computation. The point binding, family closure, path argument
  lists and selector bindings never escape this operation.
* `gated` tests for an active history before inspecting the non-variable
  body and narrows the shape check. It cuts callbacks from 1,649,400
  to 1,112,155. Instructions rise on Hexagon and Sn relative to
  `candidate` and fall slightly on Nat. Keep the simpler trial hook.

## Measure end to end

The standalone comparison includes hook installation, unsuccessful
probes, plan creation, reuse and the rest of checking. Use retired
instructions and allocated bytes from release runs with event counting
and audit disabled.
The fixed Simulation 100M rows use medians of three fresh processes
per arm. The other standalone pairs are single observations.

| Fixed input | Base instructions | Candidate instructions | Change | Allocation change | Peak RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Simulation 100M | 168,818,708,007 | 166,592,670,800 | −1.319% | −1.995% | +0.41% |
| Simulation 600M | 975,523,719,410 | 963,761,241,633 | −1.206% | −2.444% | −8.04% |
| Hexagon | 115,665,900,122 | 115,752,751,836 | +0.075% | +64 B | +0.42% |
| Sn | 88,291,789,076 | 88,377,629,165 | +0.097% | +64 B | −0.39% |
| Nat | 18,466,183,637 | 18,494,302,152 | +0.152% | +64 B | −0.16% |

The fixed long prefix allocates 159,244,182,568 bytes before and
155,351,543,288 after. Peak RSS varies in both directions across
inputs. There is no new retained environment. Hexagon, Sn and Nat
complete with 33, 113 and 87 definitions. They have zero early hits.
All three pay some extra instructions in this driver.

`compare` includes both library versions in the same executable and
selects a table at creation. Both arms pay for the body hook. The old
arm immediately declines it. `combined` repeats this experiment after
updating syntax and semantics to `a00968e4`. Keep the two checker
revisions separate. The short rows again use three runs per arm.

| Checker | Limit | Old instructions | New instructions | Change | Allocation change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed | 100M | 169,138,732,987 | 166,628,780,783 | −1.484% | −1.995% |
| Fixed | 600M | 977,503,434,464 | 963,696,196,453 | −1.413% | −2.444% |
| Updated | 100M | 168,896,609,671 | 167,015,947,580 | −1.114% | −1.995% |
| Updated | 600M | 980,318,023,756 | 966,081,679,061 | −1.452% | −2.440% |

With the hook in both arms, Hexagon, Sn and Nat change by −0.015%,
+0.008% and −0.045% in instructions with identical allocations.
The standalone regressions include changes in the lambda dispatch
and code generation. Keep the hook confined to the trial.

## Check the observation boundary

Every Simulation run exhausts its step budget (exit 3). These prefixes
do not establish a successful check. Compare exit, stdout, all
non-allocation `stats` fields and the resource endpoint (origin,
solved, metas, pending) within each revision and limit. For instance
the fixed 600M endpoint is `11452 64617 69007 0`. Earlier Glue,
readback, bound and projection counters agree between corresponding
instrumented runs. A body hit replaces one later field hit. The fixed
600M total stays at 12,028,003, including 7,155,586 early hits.
The updated 600M runs stop at `11452 64616 69006 0`. The new arm
reports 7,153,498 early hits out of 11,821,225 field hits.

Sample the first eligible visit and every 997th thereafter at each of
the two hooks. Compare a hit with ordinary replay from a snapshot
with both hooks disabled. Check result, fuel, depth, depth mark and
both watch flags. A decline leaves the observed state unchanged.
On the fixed 100M run and the completed controls the body audit
matched 957 hits and 713 declines. The later field audit matched
743 hits and 368 declines. On the updated 100M prefix the body
audit matched 944 hits and 711 declines. These checks complement
the [native boundary tests](../../../../agda-oxide/jit/eval/projection_inputs_test.ml)
and the conditional [Agda schedule proof](../../../../agda-oxide/jit/eval/projection_inputs.agda).

## Reproduce

Use macOS arm64, OxCaml 5.4.0+ox, an empty disposable `TREE`, an
empty `LAB` and Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`
at `UPSTREAM`. Use absolute paths, outside the checkout. Prepare the
fixed `base` from the checkout root. This is the previous candidate
with the existing driver and the same checker revision.

```sh
BENCH="$PWD/.x/bench/history"
OLD="$BENCH/2026_12_16_glue_segments"
PREV="$BENCH/2026_12_16_projection_inputs"
HERE="$BENCH/2026_12_16_projection_tails"
LIB=agda-oxide/jit/eval
git archive 68532420 | tar -x -C "$TREE"
sed 's/project_transported_path engine st face line/project_transported_path engine st size face line/' \
  "$OLD/driver.patch" | (cd "$TREE" && git apply --no-index -p1)
for file in glue.ml glue.mli glue_opening.ml glue_opening.mli projection_inputs.ml projection_inputs.mli
do
  git show "fe432845:$LIB/$file" > "$TREE/$LIB/$file"
done
for patch in "$OLD/segment.patch" "$BENCH/2026_12_16_glue_dispatch/route.patch" \
  "$PREV/driver.patch" "$PREV/shared.patch" "$PREV/trigger.patch"
do
  (cd "$TREE" && git apply --no-index -p1 "$patch")
done
git diff 68532420 6efe7a50 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
```

Start each branch from its stated parent. Apply patches in `TREE`
with `git apply --no-index -p1`.

* For `meter`, `pilot` and `vdef` add the respective patch to `base`.
  The first two temporarily retain references during profiling.
  The last tracks active frames in a single-worker execution.
* For `body` add [driver.patch](driver.patch) and [body.patch](body.patch)
  to `base`. Derive `live`, `solid` and `levels` independently from
  `body` using the corresponding patch.
* For `candidate` add [driver.patch](driver.patch) to `base`. Replace
  `$LIB/projection_inputs.ml` and `$LIB/projection_inputs.mli` with
  their versions at `6ccea737`. For `gated` add [gated.patch](gated.patch)
  to `candidate`.
* For `compare` start with `candidate` and put both implementations
  behind [one switch](comparison.inc). Run from the checkout root.

```sh
f="$LIB/projection_inputs.ml"
git show "fe432845:$f" > "$LAB/old.ml"
git show "6ccea737:$f" > "$LAB/recent.ml"
{
  sed -n '/^type event = /p' "$LAB/old.ml"
  echo 'module Old = struct'
  sed 's/^type event = .*$//' "$LAB/old.ml"
  echo 'end'
  echo 'module Recent = struct'
  sed 's/^type event = .*$//' "$LAB/recent.ml"
  echo 'end'
  cat "$HERE/comparison.inc"
} > "$TREE/$f"
```

For `combined` update `compare` with the current parser and checker
for this trial. The expression checker uses the new `Parse.is_erased`.

```sh
git diff 6efe7a50 a00968e4 -- agda-oxide/semantics |
  (cd "$TREE" && git apply --no-index -p1)
git archive a00968e4 agda-oxide/syntax | tar -x -C "$TREE"
```

Build each variant and run in fresh processes. For each row of
[runs.csv](runs.csv) substitute the root relative to `Cubical/`,
step limit, `SEG`, `DROP`, `TAIL` and `ROUTE`. Leave empty flags unset.
With `SEG=census` also use `LEFT=count BOUNDS=count`. Take instructions
and maximum RSS from `time` and allocated bytes from the last `stats`
column. Only use `SEG=on DROP=on` rows for performance comparisons.

```sh
cd "$TREE"
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
SEG=on TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0 \
  PAIR=1 READBACK=on PATHS=off LEFT=on BOUNDS=on CUT=0 DROP=on TRIGGER=path \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

The `tails` line contains three blocks of 112 counters for separate,
adjacent and repeated maximum plans. [locality.csv](locality.csv) uses
zero-based offsets 0–7, 9, 41 and 46–48. The first four `witness`
counters count weak tables, publications, reuses and changed tails.
The fifth counts collections. For `cases` use 0, 9, 20 and 25 to read
the first four numeric columns in the producer table. The `levels`
line counts pairs by tag, then identity and fuel deltas. Offsets 9
and 65 count two singletons with rigid atoms and zero fuel respectively.
[events.csv](events.csv) copies `fields`, `bodies`, `samples` and `route`
in that order. Empty columns indicate a missing probe.
