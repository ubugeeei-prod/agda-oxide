# Reuse private transport bounds after solving

[Decision](../../../decisions/1942_private_transport_bounds.md) ·
[EvalJIT operation](../../../../agda-oxide/jit/eval/transport_bound.mli)

## Where the work occurs

Start with the [previous readback trial](../2026_12_15_glue_path/README.md)
on Cubical's `Relation/Binary/Order/Woset/Simulation`. Keep both
openings, readback and the earlier transport rules active. Leave direct
path application off. Stop immediately after installing meta 68,856.

Each of the 1,766 expensive left paths performed twelve searches for
a fresh variable bound. In [the trace by call index](left.csv) the
first nine occurred through forcing (phase 1). Their cost plus exactly
704 other ticks predicted this phase on every such path. The last
three were in the consumer (phase 2). A value of 3 in `table` denotes
an existing shared table and 0 a rigid search.

| Phase | Ticks | Bound ticks | Shared hits | Shared writes |
| --- | ---: | ---: | ---: | ---: |
| Through force | 1,395,216 | 151,952 | 99,721 | 23,781 |
| Consumer | 250,276 | 32,224 | 12,589 | 3,705 |

Bound searches explain the variation but only 10.89% of the work
through force. Reusing just an answer would lose shared writes and
could change future fuel costs. The [whole prefix](walks.csv) has a
larger opportunity elsewhere. The table groups all completed calls,
including the ones above. Ticks include forcing, visits count calls
to the recursive walker, and changed forces returned a different
value by identity.

| ID | Entry state | Calls | Ticks |
| --- | --- | ---: | ---: |
| 8192 | Rigid | 45,445 | 69,298 |
| 8193 | Live, solution counter differs | 6,087 | 8,716,516 |
| 8194 | Live, current, no table yet | 17,093 | 1,007,636 |
| 8195 | Current table, opening reuse unavailable | 7,902 | 405,068 |
| 8196 | Current table, definition | 206 | 75,222 |
| 8200 | Current table, lambda | 387,355 | 5,968,667 |

Group 8193 starts with private scratch. In [a diagnostic run](captures.csv)
keep the last 64 observations for lambda walks with at least 64
visits outside trials. Look for the same solution count, body,
capture mask and live argument identities. Of 4,000 observations,
2,038 matched (`same`) for 2,643,337 ticks with no difference in
answer, cost or measured walk depth. Among the remaining observations,
909 differed from the nearest comparable entry only in the first
live capture (`first`), 798 had other differences (`more`), and
255 lacked such an entry (`new`). This ring uses strong references
and only describes the input.

## Guard the first two visits

The ordinary private walk starts consulting its identity table only
after 256 visits. Allow the root lambda and its first live child to
be rebuilt. Match the child's rigid level, closure and captures, or
applied head and operands. Every later input must match by identity,
even an equal sibling. Keep exact solution and demand guards, require
ready operands and preserve the earlier observer invalidation.
Conservatively veto unsupported forces. Add 256 levels to the measured
peak as headroom in this driver. The library accepts only successful
observations and charges the full recorded fuel before returning a
result.

The [screen](variants.csv) varies only placement, publication
threshold and first-child policy. Full guards admit rebuilt wrappers.
Exact guards require the original first child. Count rows include
instrumentation. Each row is a single run.

| Buckets × ways | Threshold | First child | Hits | Replaced ticks |
| --- | ---: | --- | ---: | ---: |
| 16 × 4 | 256 | Full | 1,192 | 2,189,897 |
| 8 × 8 | 256 | Full | 2,531 | 4,073,701 |
| 16 × 8 | 256 | Full | 2,589 | 4,131,457 |
| 8 × 12 | 256 | Exact | 1,805 | 2,479,275 |
| 8 × 12 | 256 | Full | 2,595 | 4,287,309 |
| 8 × 16 | 256 | Full | 2,599 | 4,328,883 |
| 8 × 12 | 128 | Full | 2,606 | 4,289,320 |
| 8 × 12 | 512 | Full | 2,510 | 4,247,138 |
| 8 × 12 | 1,024 | Full | 224 | 1,982,845 |

Choose 8 × 12 with a 256 tick threshold. The wrapper check recovered
1,808,034 additional ticks. With 16 ways the uninstrumented screen
retired 117,001,184 fewer instructions in one run but allocated
111,648 more bytes and required 32 additional slots. We favored the
smaller lookup bound. The screen does not establish an optimal width.

## Process measurements

[Raw runs](runs.csv) include setup, misses, installation and reuse.
Each line below gives medians of three fresh processes. Compare on
and off in the same executable. Also build `resume` separately without
the dispatch to check how much the integration itself changes the result.
Counter and audit runs are separate.

| Build and budget | Bounds | Retired instructions | Allocated bytes | Peak RSS in bytes |
| --- | --- | ---: | ---: | ---: |
| Previous resume, fixed | Absent | 162,945,694,738 | 24,776,294,184 | 473,120,768 |
| Trial, fixed | Off | 162,895,444,497 | 24,776,294,344 | 472,170,496 |
| Trial, fixed | On | 160,193,888,515 | 24,770,636,968 | 471,924,736 |
| Standalone, 100M | Off | 196,427,052,817 | 31,041,621,432 | 488,865,792 |
| Standalone, 100M | On | 193,816,702,194 | 31,035,963,000 | 486,621,184 |
| Integrated, 100M | Off | 196,367,768,970 | 31,041,622,112 | 485,982,208 |
| Integrated, 100M | On | 193,815,090,978 | 31,035,963,680 | 482,017,280 |

Median instructions fell 1.66% against off, 1.69% against the previous
binary and 1.33% in the standalone comparison without earlier EvalJIT
rules. Repeating the standalone experiment on `64dd4cdd` reduced
instructions by 1.30%. The integrated audit reproduced all 2,595 hits
with the same charges. Compare each build at its own budget.
The machine ran other builds during these trials. Avoid interpreting
small differences as wall-time or peak memory improvements.

## Differential checks and controls

All fixed runs stopped at origin 11,459 with 64,459 solutions, 68,888
metas, 32 pending and 8,155,650 ticks left out of 100 million. The
driver deliberately exhausts the remaining fuel (exit 3). The same
91,844,350 logical steps were paid in every case. Replacing traversal
with a charge covered 49.19% of group 8193 and 4.67% of the full prefix.

The [audit](observations.csv) saw 5,972 candidate calls across 246
owners. Of the misses, 1,133 long walks passed the depth and effect
observer and two were vetoed. The library checks further conditions
before installation. For all 2,595 hits, replay from the entry fuel
with a fresh evaluator cache and a copied scope. Compare answer,
remaining fuel, depth, solver and meta counts, pending list identity,
line count and the disabled bound table. All matched, including a
second run without the earlier transport rules. With these rules on,
the earlier driver also verified 26,139 right openings, 20,638 left
openings and 72,220 readbacks. Its admission decision stayed at one
keep and zero drops. These are TrustedEval comparisons. The
[safe specification](../../../../agda-oxide/jit/eval/transport_bound.agda)
models the early visits under a valid observation premise.

In [uncut controls](controls.csv) the three smaller roots completed.
Standard output was byte-identical within each comparison. All 34
Hexagon hits passed a separate replay. Below, each change compares
one on run against one off run in the trial binary.

| Root | Limit | Exit | Instructions | Allocated bytes, change | Peak RSS, change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Woset | 100M | 0 | −0.017% | +28,096 | −0.061% |
| Displayed/Subst | 100M | 0 | +0.044% | +27,216 | +0.019% |
| HITs/SmashProduct/Hexagon | 100M | 0 | −0.226% | +2,853,200 | −16.776% |
| Simulation | 100M | 3 | −1.534% | −5,657,376 | +0.861% |
| Simulation | 300M | 3 | −0.538% | −5,657,376 | +1.559% |
| Simulation | 600M | 3 | −0.139% | −5,657,376 | −0.756% |

The Woset and Subst controls had zero hits. Hexagon needed 84,696
visits to replace just 14,386 ticks. Its separate count run reached
1,199,783,936 bytes RSS, close to the off run. Do not infer a memory
saving from the on run.

**Every Simulation run exited 3.** The uncut runs agreed on the resource
diagnostic and exit state within each budget. At 100M there were 64,475
solutions and 33 pending. Both larger budgets reached 64,499 solutions
and zero pending. No successful check was published. The 600M count
still reported 5,972 visits and 2,595 hits. Meanwhile left openings
grew to 116,544 and readback hits to 410,684. For the remaining work,
investigate the 270,985 shallow one-write searches with unchanged
forces in group 8200 on the fixed prefix. Any specialization has to
preserve their exact effects on the shared table.

## Reproduction

Use the pinned OxCaml 5.4.0+ox toolchain, macOS arm64, one worker and
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` at `UPSTREAM`.
Keep the patches in disposable trees. Start in the repository with
these paths and identify the revision that added the operation.

```sh
dir=.x/bench/history/2026_12_15_glue_bounds
patches="$PWD/$dir"
jit=agda-oxide/jit/eval
implementation=$(git log -1 --diff-filter=A --format=%H -- "$jit/transport_bound.ml")
```

### Paired openings and readback

Start each build with the [previous reproduction](../2026_12_15_glue_path/README.md#reproduction)
through `resume.patch`. The previous report is `aff2071f` and its
base is `5897a64a`. After that recipe, return to the repository and
restore `patches="$PWD/.x/bench/history/2026_12_15_glue_bounds"`.
Use `work` for the directory containing that resume tree.

- Build `resume` unchanged for the previous binary.
- For the [path census](left.patch) apply only `left.patch`. For the
  [whole census](whole.patch) apply only `whole.patch`. It prints
  groups 8192 and up and a body histogram below 8192 already included
  in 8200. Apply [children.patch](children.patch) on top of `whole.patch`
  for the capture study. All three use `LEFT=count`. In `probe` rows
  a positive gap means a match. Otherwise bucket the nearest differing
  mask as −1, 1 or other. The body hashes are diagnostic labels.
- For `trial` copy the two operation files and apply [trial.patch](trial.patch).
  For `variants` also apply [variants.patch](variants.patch) and supply
  `BUCKETS`, `WAYS`, `THRESHOLD` and `FORM` from the screen row.

```sh
git archive "$implementation" "$jit/transport_bound.ml" "$jit/transport_bound.mli" |
  tar -xf - -C "$work"
(cd "$work" && git apply --no-index "$patches/trial.patch")
```

### Standalone build

Start from `5d8eebec` with only the new EvalJIT module, exports and
tests from the implementation change. Apply [standalone.patch](standalone.patch)
to install the measurement driver without any earlier EvalJIT rules.
For the integrated runs use `64dd4cdd` in place of `5d8eebec`. This
includes the [record section correction](../../../decisions/1902_record_section_erasure.md).
Both sets use the same operation, release profile and private driver.

```sh
work=$(mktemp -d)
git archive 5d8eebec | tar -xf - -C "$work"
git diff -U1 "$implementation^" "$implementation" -- "$jit" |
  (cd "$work" && git apply --no-index)
(cd "$work" && git apply --no-index "$patches/standalone.patch")
```

### Run one row

Build the release checker in the selected tree. The following is
`on1`. Use `CUT=0` for controls and replace the root under `Cubical`
and step limit from the row. For Woset drop `/Simulation`. The
standalone build reads only `BOUNDS` and always runs without a cutoff.

```sh
cd "$work"
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0 PAIR=1 \
  CUT=64459 LEFT=on READBACK=on PATHS=off BOUNDS=on \
  /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 100000000 \
  --include "$UPSTREAM" \
  "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use `BOUNDS=off` for the same binary without dispatch to the new
handler. Use `count` for counters and `audit` for replay. `LEFT`
controls counting and replay of the earlier openings and readback.
`TRIAL=off` disables the earlier transport rules. The last `stats`
field is `Gc.allocated_bytes`. Retired instructions and maximum
resident bytes come from `time -lp`. Empty fields in the CSV mean
that the corresponding measurement was disabled or inapplicable.
