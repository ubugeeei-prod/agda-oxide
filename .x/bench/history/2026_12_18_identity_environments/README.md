# Shared identity environments for transport lines

[Decision 2439](../../../decisions/2439_identity_environments.md)
explains the representation, the first live slot and the EvalJIT guard.
The [previous census](../2026_12_18_level_visits/README.md) found
4,289,442 descending environments on one part of the original trace.
Here the line builders certify their own immutable lists, including
suffixes used underneath ordinary captures.

## Equal progress in Cubical Woset Simulation

Measure through the return of Glue image 2,492 at origin 15,690.
An image is one argument at one face after application to erased
evidence. Use the module fuel for steps. Process instructions, peak
resident bytes and cumulative allocation include imports, measurement
and shutdown. Each row compares two fresh release processes after
integrating the intervening upstream changes.

| Metric | Original | Retained | Change |
| --- | ---: | ---: | ---: |
| Module steps | 1,339,634,047 | 1,138,833,054 | −14.99% |
| Steps inside images | 78,747,837 | 69,919,818 | −11.21% |
| Steps from return 1,108 to return 2,492 | 467,734,348 | 347,915,610 | −25.62% |
| Instructions | 1,454,769,189,404 | 1,428,109,374,957 | −1.83% |
| Allocated bytes | 241,690,657,720 | 235,222,726,624 | −2.68% |
| Peak RSS in bytes | 1,389,576,192 | 1,461,862,400 | +5.20% |

Of the 200,800,993 steps saved, 191,972,974 are outside the image
hooks. Each avoided bare variable is cheap. A step reduction of this
size does not imply a similar instruction reduction. The two matched
pairs both have a higher resident peak. The table itself owns only 64
list cells, their bare variables and 65 immutable entries. These
measurements do not isolate the cause of the RSS increase.

All 2,492 image records agree across the matched runs on comparison,
slot, level, face map, depth, solver state and the rolling digest which
includes input and result hashes. The 296 sampled assignments also
agree on all non-cost fields. Hashes can collide. See the [process
totals](runs.csv), [image extracts](images.csv) and [assignment
extracts](assignments.csv). A vertical bar separates entries in a face
map. These are progress checks. The module remains incomplete.

## Separate construction from traversal

The initial series uses the same base revision for every variant.
The percentages compare each variant with stock.

| Variant | Steps saved | Instructions | Allocation | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| pool | 57,528,527 | −1.22% | −2.47% | +0.02% |
| known | 126,615,065 | −1.62% | −2.61% | −2.63% |
| tails | 133,900,843 | −1.34% | −2.61% | +3.30% |
| all | 200,800,993 | −1.94% | −2.68% | +4.23% |
| guard | 200,800,993 | −1.82% | −2.68% | +3.34% |

- Pool shares lists at the five producers. The walker is unchanged.
  A [construction count](construction.csv) from process start through
  the stop sees 8,216,029 requests covering 118,689,184 slots. All fit
  the 64-cell limit. Changed physical sharing can also affect later
  work. The count alone does not establish where steps were saved.
- Known tests identity in selective live walks eligible for the shared
  table. For full masks it checks only the initial list.
- Tails also checks suffixes below prefixes and covers binders that read
  every cell. This saves another 7,285,778 steps but adds instructions.
- All extends the shortcut to private and exact walks. This diagnostic
  variant lacks the new EvalJIT replay guard. Use it only to measure
  the ordinary walk with no private version replay.
- Guard uses the common walker and checks the stop in the EvalJIT
  frame. The image and fuel sequences match all. The isolated
  [version tests](../../../../agda-oxide/jit/eval/transport_bound_test.ml)
  exercise replay. The process difference between these builds also
  includes walker changes and cannot price the guard by itself.

## Fixed budget

Allow both initial builds to spend the full 1,400,000,000 module
steps. Stock completes 2,640 images and the retained version completes
3,480 (+31.82%). All 2,640 common records match on the same fields as
above. Both exhaust the budget at solve 65,585, 69,981 metas and
eight pending constraints. The extra progress costs 4.79% more
instructions and 6.86% more cumulative allocation at this fixed
budget. There is no demonstrated improvement in completed solves.

## Count the skipped cells

The [pool census](census.csv) inspects up to 128 cells per closure
on entry at origin 15,690, solve 65,585. No environment crosses that
limit. Empty, full and mask denote no slots, a fallback to all slots
and a positive mask. All denotes an exact or unselective walk. Shared
means eligible to use a shared bound table, even before its first
allocation. For each identity suffix, count live positions after its
first selected slot. The estimates restrict the start to the original
list, the first live cell, the first four live cells or any position.

The unrestricted estimate is 211,939,111 positions. This includes
tails the original check could leave unread, for example after a
failed component. Instead, count [actual stops](cuts.csv) on the
integrated implementation after the first live slot has returned.
Count only selected positions in the remainder. The diagnostic
counts the cells separately without charging evaluator fuel.

| Walk | Stops | Omitted live cells |
| --- | ---: | ---: |
| Shared, all live | 4,558,333 | 58,180,570 |
| Shared, positive mask | 5,666,140 | 6,974,157 |
| Private, all live | 4,899,102 | 80,235,147 |
| Private, positive mask | 1,948,728 | 2,061,768 |
| Total | 17,072,303 | 147,451,642 |

These counts are local to the new trace. The measured reduction over
pool is 143,272,466 module steps. Shortening a walk can also change
table activation, later hits and which walks execute. Neither count
is a prediction of process instructions.

## Completed controls

Use [three fresh processes](controls.csv) per root per variant on the
initial revision. All 30 checks succeed with byte-identical stdout
for each root. The changes below compare medians. Small differences
may include code layout and run variation.

| Key | Root under `Cubical/` | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | +0.20% | +1.92% |
| sn | HITs/Sn/Multiplication | +0.19% | −0.10% |
| nat | Data/Nat/Root | −0.33% | +0.39% |
| join | HITs/Join/Properties | +0.29% | +1.62% |
| poly | Algebra/Polynomials/UnivariateList/Base | −0.31% | +2.84% |

## Reproduction

Use the pinned OxCaml 5.4.0+ox on macOS arm64. Set `UPSTREAM` to
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`. Use separate
trees. Initial stock is `8a0e8df62610bec5a7b2f7f64f73dd8d7470fa2f`.
The integrated pair uses `2098cacb174334c10678a971ec9dda81063f5b6d`
and its two implementation commits. To reproduce the initial retained
build, apply the production changes of these commits to initial stock.
There are no overlapping upstream edits in these files. The initial
build predates comment and interface documentation edits.

For Woset apply the [assignment markers](../2026_12_17_woset_handlers/probe.patch),
[image hook](../2026_12_18_glue_readback/observe.patch),
[Glue instrumentation](../2026_12_18_glue_readback/after.patch) and
[dense logging](../2026_12_18_level_visits/dense.patch) in that order.

- Use [pool](pool.patch) on initial stock. Add [known](known.patch)
  to pool and [tails](tails.patch) to known. Apply [all](all.patch)
  separately to pool. These are ablations for the ordinary checker.
- Use the retained code for guard. The integrated pair in the first
  table is `mergedStock` and `mergedGuard`. The pairs use identical
  module steps and observation hashes across revisions.
- For the fixed budget runs apply [progress](progress.patch) to initial
  stock and guard. Use `READ28=4096` for before and more respectively.
- For diagnostics alone apply [census](census.patch) to pool or
  [cuts](cuts.patch) to mergedGuard. Record cumulative totals at
  returns 1, 180, 1,108 and 2,492. The census rows 0–3 give the shared
  mask classes, 4–7 the private classes and 8–9 the two construction
  size ranges. The cut rows contain four groups of four counters in
  table order. Both runs match their reference traces on reported
  image digests and fuel. Exclude diagnostic process costs.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

All Woset runs exit 3 at the requested image or step limit. No run
reaches the single-quotation safety stop. For controls use base and
kept without probes or probe variables, change the root, append
`.agda` and use a limit of 100,000,000 steps.
