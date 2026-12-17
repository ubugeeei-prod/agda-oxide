# Closing a field through the last captured slot it reads

[Decision 2352](../../../decisions/2352_transport_prefix.md) extends
[Glue field closure](../2026_12_17_glue_fields/README.md) to paths,
applied records and functions with an applied record domain. All runs
here use the ordinary native evaluator. No run uses the EvalJIT driver.

## Woset Simulation

### Isolate the large read

Follow `Cubical/Relation/Binary/Order/Woset/Simulation.agda` through
solution 65,243. At origin 14,578, depth 8 and context size 12, mark
each call that transports a path field with four applications. The
[first call](fields.csv) takes just 11 steps in the original. The
problem occurs before the second such call returns. In a diagnostic
trace a dependent pair appeared at depth 14 about 3,600 steps after
the first call. Rebuilding the pair exposed a Pi with 63 cells, then
a nested lambda with 62. Both exceeded the line builder's limit of 40.

Use a budget of 540 million module steps. Start the interval when
the first matching call **returns**. End at the second return or when
the budget runs out. Each marked call starts with the same argument
hash, 69,640 metas, 4,322 retractions and 9,702 pending equations.
The representation of the closed line changes. The result hash at
every return is 12008500. Hashes check alignment only.

| Run | End | Interval steps | Allocated bytes since first return | Peak RSS, whole process |
| --- | --- | ---: | ---: | ---: |
| Original | Budget | ≥28,209,717 | 16,489,521,632 | 1,947,369,472 |
| New fields, keep the old environment limit test | Budget | ≥29,159,794 | 17,028,565,464 | 1,979,826,176 |
| Shorten environments, keep ordinary path quotation | Return | 28,933 | 6,197,064 | 1,166,360,576 |
| Complete change | Return | 28,948 | 6,194,248 | 1,115,078,656 |

The old version spent at least 974 times as many steps as the new
one in this interval alone. For budget stops the allocation delta ends
at process exit and includes failure reporting. For returns it ends at
the second marker. The [process totals](runs.csv) cover different
amounts of checking. None of these runs completes Simulation.

The record and environment changes get past the large read. Direct
path closure costs 15 extra steps between the two returns here, but
saves 1,837,780 steps up to solution 65,243 compared with the variant
that closes records alone. Without it, reaching that solution takes
887,850 more steps than in the original.

### Same assignment on both sides

Compare `stockprefix` and `pricedprefix` at the same assignment, before
the large read. The [18 sampled states](assignments.csv) agree through
the retraction count across all seven runs. The rolling digest starts
at solution 64,621 and includes a bounded hash of each assigned value.
These are single processes with identical diagnostic hooks.

| Through solution 65,243 | Original | Complete change | Change |
| --- | ---: | ---: | ---: |
| Module steps | 511,213,745 | 510,263,815 | −0.19% |
| Retired instructions | 1,179,911,941,776 | 1,175,308,867,111 | −0.39% |
| Process allocation in bytes | 169,233,163,040 | 168,726,693,808 | −0.30% |
| Peak RSS in bytes | 1,139,752,960 | 1,122,058,240 | −1.55% |

### What remains after the second return

Continue in a separate [queue probe](queue.csv) with a limit of 560
million steps. It ends at the same origin and solution with 2,147,112
pending equations. All 2,147,112 ordinary postponements here compare
a flexible head with a rigid one, in either order. The first 9,702
predate both path calls.

Search the last 32 queued equations for the same level, origin,
inversion depth and argument depth, excluding guarded equations.
Respect the direction of comparison. The following counts overlap.

| Candidate condition | Count | Fraction of offers |
| --- | ---: | ---: |
| Both values physically identical to a previous pair | 32,636 | 1.52% |
| Also accept matching rigid or flexible heads with shared arguments | 481,980 | 22.45% |
| Same wider test against just the previous equation | 1,708 | 0.08% |

The wider test follows up to 16 eliminations and accepts an identical
remaining tail. It compares argument values by identity and projections
by their indices and identifiers. These counts describe opportunities
to investigate. No queue mutation or comparison result depends on
the diagnostic. Its extra search work is included in `q560` only.
The final row gives totals at exit, without a sampled level or depth.

## Scaling and completed checks

The [scaling fixture](scaling.csv) builds a family with two uses of
one child in different argument positions per level. Measure initial
setup and field transport separately. After each measurement reopen
the result at zero, one and an interior variable. Compare the quoted
terms by structural equality with ordinary abstraction. Both builds
pass 108 combinations of four modes, three field types and nine
heights. The domain case nests a 63-cell lambda inside a record under
a 63-cell Pi.

| Native field | Height | Steps before | After | Bytes before | After |
| --- | ---: | ---: | ---: | ---: | ---: |
| Path | 0 | 5 | 18 | 1,976 | 3,744 |
| Path | 14 | 16,389 | 18 | 8,725,992 | 3,744 |
| Record | 0 | 3 | 13 | 1,184 | 3,000 |
| Record | 14 | 16,386 | 13 | 8,725,200 | 3,000 |
| Record domain | 0 | 6 | 47 | 2,768 | 6,648 |
| Record domain | 4 | 22 | 47 | 10,592 | 6,648 |
| Record domain | 6 | 70 | 47 | 35,552 | 6,648 |
| Record domain | 14 | 16,390 | 47 | 8,726,784 | 6,648 |

Input construction is linear in height. Ordinary quotation expands
both children recursively. Closing the field takes constant work in
height for this fixed environment and pays more on small inputs.
Later demand for the entire tree can still incur the expansion.

The [controls](controls.csv) use uninstrumented executables, three
fresh processes on each side and a limit of 100 million module steps.
All 18 checks succeeded with byte-identical output per root.

| Input | Definitions | Median instructions before | After | Change | Median RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data/Nat/Root | 87 | 18,742,174,484 | 18,764,399,815 | +0.12% | +0.87% |
| HITs/Sn/Multiplication | 113 | 62,887,376,635 | 62,920,617,588 | +0.05% | −1.27% |
| HITs/SmashProduct/Hexagon | 33 | 87,365,379,821 | 87,391,807,236 | +0.03% | +0.36% |

## Replay

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start each run from a
clean copy of `62dfb192`. For the candidate copy only
[eval_function.ml](../../../../agda-oxide/semantics/core/eval/eval_function.ml)
and [eval_fields.ml](../../../../agda-oxide/semantics/core/eval/eval_fields.ml)
from `1ed4e320`. Apply patches in order to separate scratch trees with
`git apply --no-index --directory="$TREE" "$HERE/probe.patch"` using
a relative tree path. No measurement hook is part of the evaluator.

| Variant | Implementation | Patches in order |
| --- | --- | --- |
| original | Original | [probe](probe.patch) |
| candidate | Candidate | probe |
| no_prefix | Candidate | probe, [reject all long environments](no_prefix.patch) |
| no_path | Candidate | probe, [omit path case](no_path.patch) |
| queue | Candidate | probe, [queue](queue.patch) |

Build inside the copy using
`dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe`.
For Simulation set `STOP` and `RETURN` to `stop_at_solution` and
`stop_at_return` from the CSV. Zero disables a stop. The probe also
limits each shared quotation to 1,048,576 visits from solution 65,000
onwards. No recorded run hit that limit. Intentional stops and fuel
exhaustion both exit with status 3. Use a million times `limit_m` as
`STEPS`, and the full Cubical-relative path including the initial
`Cubical/` and final `.agda` as `FILE`.

```sh
SOLVE21="$STOP" EDGE21="$RETURN" /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 --eval-mode native \
  --diagnostics compact --max-steps "$STEPS" --include "$UPSTREAM" "$UPSTREAM/$FILE"
```

For controls omit all patches and probe variables. The CSV input names
are `nat`, `sn` and `hex` in table order. For scaling apply only
[scaling.patch](scaling.patch) to each implementation with the original
tests. Build and run `_build/default/agda-oxide/semantics/core/eval_test.exe`
with the same release profile and collect the `scale21` records.
Allocation measurements use differences of `Gc.allocated_bytes`.
