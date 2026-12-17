# Share reopened applications in cubical readback

In the [previous driver](../2026_12_17_inspection_peaks/README.md#beyond-the-matched-prefix),
Woset Simulation reached inspection 406 and then consumed most of the
instructions in the run. Measure the next assignment in both the ordinary
checker and the private EvalJIT driver. The [change](../../../decisions/2345_cubical_readback.md)
is in their common evaluator. All Simulation figures below describe
prefixes. The module has not completed.

## Matched work

Stop immediately after assigning meta 69,012 at origin 11,293. All
four processes recorded solved count 64,621, 69,017 metas, zero postponed
constraints, depth two, 4,358 retractions and value hash 486658054.
Use [original21 and standard21](normal.csv) for the checker, and
[old21 and new21](private.csv) for the driver. Each long row uses one
process per side with only the progress probes and the driver's usual
counters. The readback counters are off.

| Path | Metric | Before | After | Change |
| --- | --- | ---: | ---: | ---: |
| Ordinary | Module steps | 678,648,788 | 497,851,974 | −26.64% |
| Ordinary | Retired instructions | 4,924,722,503,009 | 1,107,770,491,102 | −77.51% |
| Ordinary | Allocated bytes | 441,823,795,952 | 163,428,651,264 | −63.01% |
| Ordinary | Peak RSS in bytes | 1,848,999,936 | 937,738,240 | −49.28% |
| Private | Module steps | 587,081,170 | 405,326,169 | −30.96% |
| Private | Retired instructions | 4,629,927,609,419 | 828,425,862,669 | −82.11% |
| Private | Allocated bytes | 380,667,112,488 | 106,006,920,976 | −72.15% |
| Private | Peak RSS in bytes | 2,036,285,440 | 870,285,312 | −57.26% |

The private driver agreed at all 406 inspections on ordinal, opening
count, origin, solved count, retractions, depth, body hash and rolling
digest. See [selected markers](inspections.csv). From entry 406 alone
the step cost to the assignment fell from 87,151,328 to 8,896,951.
The earlier part also got cheaper. The two executables have different
evaluator snapshots and observer sites. Compare within each pair.
A hash is an alignment check and cannot establish equivalence.

The later [assignment sequence](assignments.csv) from 64,621 through
64,635 agrees between `standard35` and `new35` on every field up to
retractions. They used 504,484,570 and 411,958,765 steps respectively
through the last assignment. After integrating the concurrent transport
change, `joint35` matched all 15 assignments, including the same step
count as `standard35`. The previous 600-million-step private
run exhausted its budget at 64,634. The checker and driver can spend
different amounts of fuel on the same work. Weak inputs in the driver
can also disappear at different times.

### Earlier ordinary prefix

Use medians of three fresh processes on each side at inspection 140.
All 140 markers agreed in every run through the rolling digest. The
intermediate `quot140_1` with just the table change used the same steps
as the final version here. The expensive Glue fallback appears later.

| Metric | Before | After | Change |
| --- | ---: | ---: | ---: |
| Module steps | 181,621,696 | 156,898,637 | −13.61% |
| Retired instructions | 439,076,053,780 | 347,105,877,122 | −20.95% |
| Allocated bytes | 60,445,324,896 | 51,595,853,744 | −14.64% |
| Peak RSS in bytes | 1,596,129,280 | 806,600,704 | −49.47% |

### Completed ordinary controls

Run each uninstrumented binary three times per root at 100 million
steps. The outputs matched byte for byte. Compare the medians of
`raw` and `main` in [normal.csv](normal.csv). The additional `integrated`
runs check the combined tree and are excluded from these medians.

| Cubical root | Definitions | Instructions before | After | Change | Peak RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data/Nat/Root | 87 | 18,734,253,414 | 18,748,018,425 | +0.07% | +0.06% |
| HITs/Sn/Multiplication | 113 | 82,061,055,863 | 65,637,344,843 | −20.01% | −25.97% |
| HITs/SmashProduct/Hexagon | 33 | 106,734,688,840 | 89,248,276,326 | −16.38% | −6.05% |

## Which work disappeared

Measure table visits starting at entry 406 in the private driver.
`lastsolve` and `count21` stop at the same assignment as above. There
were 32 large traversals on each side. Every sampled table belonged to
a pending-meta query. The first stack in `where19` reached
`Metas_solutions.settle_obligations` through `solution_has_meta`.
The solution itself was already available. The checker still had to
find any unresolved parts.

| Work through assignment 64,621 | Before | After |
| --- | ---: | ---: |
| Visits with an active table | 1,301,301,572 | 19,464,515 |
| Large traversals | 32 | 32 |
| Steps from inspection 406 | 87,151,328 | 8,896,951 |

This removes 98.50% of the visits. Each traversal still pays its
initial 4,096-node warmup. Visits count nontrivial queries entering
an active table, including hits. They exclude direct leaf answers.
A visit need not charge a step. It can still hash a value, scan a
bucket, allocate and reopen a closure. This explains why the change
in retired instructions exceeds the change in steps.

[Samples](samples.csv) record visits just before lookup. At visit
33,554,432 of the first old traversal, only 12,272 primary hits and
40 overflow hits had occurred. The new traversal finished before
524,288. The guard reuses an application even when its bare bound
variables were rebuilt. The binder, code, opening level and shared
environment tail must still match. A collision alone contributes no evidence.

### Policy trials

Use the private inspection 140 for these trials. The first row uses
the unmodified driver. The other rows have the same experimental
switches and a visit clock. All rows match the first 140 markers.

| Run | Policy | Steps | Retired instructions |
| --- | --- | ---: | ---: |
| `base140` | Existing policies | 161,067,437 | 361,312,689,444 |
| `rotate` | Rotate collisions | 152,508,452 | 328,024,036,605 |
| `primaryvars` | Match rebuilt variables, retain last sibling | 136,882,626 | 275,692,142,297 |
| `reopen` | Match rebuilt variables and rotate | 135,938,724 | 271,978,439,661 |
| `costly` | Require 16 visits for overflow | 135,201,182 | 276,100,325,792 |
| `recent1k` | 1,024 overflow buckets | 134,456,378 | 269,739,555,897 |
| `prefix64` | Hash up to 64 meaningful nodes | 136,480,902 | 284,659,401,387 |

Keep the existing 64 face buckets. The larger overflow trial saved
less than 1% of instructions over `reopen` and used sixteen times as
many overflow slots. A deeper hash or extra admission work also cost
instructions. The shipped policy limits the extension to cubical
reads and preserves the separate signature policy.

## Later costs and rejected trials

The trial `rotate515` with a larger table and the old Glue line
builder reached 13,107,593,216 bytes peak RSS. It was terminated
manually (status 143). A stack sample showed unshared abstraction
in `transport_glue`. Exclude that row from comparisons. The two
programs agree on the 15 assignments using shared readback
per component, including eight large reads at origin 11,310 in the
private probe.

The diagnostic runs `share19` and `vars19` stop at 67,108,864 total
table visits past inspection 406. At origin 14,578 and solved count
65,243, one quotation had already performed 41,257,660 visits in
`share19`. The process reached 5,374,820,352 bytes peak RSS. Equal
visit limits do not imply equal progress. The shorter `where19` stack
at 1,048,576 visits shows `transport_glue` closing the equivalence
line when the direct branch rule missed. It stops at 4,194,304 visits
in one read.

In `closing`, try the existing `close_transport_line` on that fallback.
The first inspection already changed depth and body hash. The checker
exhausted 600 million steps at the same origin with 9,702 postponed
constraints and 7,237,664,768 bytes peak RSS. Keep this experiment
separate. The remaining question is how to select the demanded endpoints
without materializing the equivalence line. None of the bounded probes
establishes a full-run memory bound.

## Reproduce

Use macOS arm64, the pinned OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. In separate trees
build with `dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe`.
Apply each named patch to the indicated source tree, for example
`git apply --no-index -p1 --directory="$TREE" "$HERE/assignment.patch"`
from the checkout with a relative tree path. Keep measurement hooks
out of the production executable.

Run a fresh process for each CSV row. Set `UPSTREAM` to the Cubical
root, `STEPS` to a million times `limit_m` and `FILE` to
`Cubical/Relation/Binary/Order/Woset/Simulation.agda` for `sim` and
all private runs. For `nat`, `sn` and `hex`, use the three control
paths in order under `Cubical/` with extension `.agda`.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps "$STEPS" --include "$UPSTREAM" \
  "$UPSTREAM/$FILE"
```

Take retired instructions and maximum resident set size over the entire
process, including startup and imports. Use `Gc.allocated_bytes` for
cumulative allocation where available and subtract remaining fuel from
`STEPS` for module steps. Check exit status and the actual stop event.
Deliberate assignment and visit stops raise step exhaustion, also status
3. Only status 0 counts as a completed check. The stdout checksums use
`cksum` and depend on the path to the checkout.

### Ordinary builds

* `raw` uses `25e1ea7f`. For `main` replace only `eval_quotation.ml`,
  `eval_glue.ml` and `eval_function.ml` under
  `agda-oxide/semantics/core/eval/` with the versions from `3deabb72`.
  `integrated` uses the whole `3deabb72` tree including the concurrent
  [rigid transport change](../2026_12_17_rigid_transport/README.md).
  `raw600` ran to ordinary budget exhaustion and has no matching stop.
* For `before` and `after`, apply the
  [inspection patch](../2026_12_17_inspection_peaks/raw.patch) to
  `raw` and `main`. For `quot` take only the quotation change from
  `main` before applying the same patch. Set `OPS18=140`. Compare
  the first eight fields after `stock18` and use the ninth for
  remaining fuel. Read `alloc18` at exit.
* For `stockold`, `stockend` and `integratedmark`, apply
  [assignment.patch](assignment.patch) to `raw`, `main` and
  `integrated` respectively. Set `SOLVE19` to the recorded stop.
  Read `assign19` in [column order](assignments.csv), then `alloc19`
  for process allocation. The probe is specific to this workload.
  It records only counts 64,621 to 64,635.

### Private builds

Use `final` from the [inspection recipe](../2026_12_17_inspection_peaks/README.md#reproduce)
as `base`. Start each variant with a fresh copy of `base` and use the
following environment plus the space-separated settings in `flags`
of [private.csv](private.csv). Leave other switches unset.

```sh
export SEG=census TRIAL=peak LOCAL=1 WIDTH=1024 SAVING=5 SETUP=32 WIDE=0
export PAIR=1 READBACK=on PATHS=off LEFT=count BOUNDS=count CUT=0
export DROP=count TRIGGER=path FLOW=count DIGEST=on
```

* Use `oldp` for `base` with [assignment.patch](assignment.patch).
  For `fresh` apply the same patch and copy the same three evaluator
  files as for `main`. Use `alloc19` here and the last field of
  `stats` for other private builds. Compare the first eight fields
  following `owner15` and use the ninth for remaining fuel. The
  inspection trials stop at `finish15` with status 79.
* [trial.patch](trial.patch) tests rotation, matching, hashing and
  retention policies. The high-memory `rotate515` is a historical
  interrupted observation. Exclude it from routine reproduction.
* [phase.patch](phase.patch) adds `summary19` with the number of
  samples and total visits after inspection 406. It also adds
  `read19` samples at powers of two and million-node intervals.
  [samples.csv](samples.csv) keeps fields 1–13 on entry to each
  origin, selected milestones and the final sample. Query 2 is a
  pending-meta test and 0 is full quotation. Overflow 1 keeps the
  last rejection and 2 rotates. The counters include only traversals
  with an active table. They are diagnostic and affect allocation.
  The experimental switches have broader scope than the final guards.
  Use the assignment builds to measure the actual change.
* For `window` apply [window.patch](window.patch) on top of `phase`.
  It records stacks and adds the per-read stop. For `close` apply
  [close.patch](close.patch) on top of `window`. The diagnostic
  assignment logger ends at 64,820, so `SOLVE19=65244` has no effect.
  `end` records ordinary exhaustion. Neither fallback trial counts as
  an aligned end-to-end comparison.
