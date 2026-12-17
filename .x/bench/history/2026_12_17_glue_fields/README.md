# Keeping a Glue field open through transport

The [previous experiment](../2026_12_17_cubical_readback/README.md)
reached an equivalence line with more than 41 million readback visits.
[Closing the field earlier](../../../decisions/2351_glue_fields.md)
lets an existing endpoint rule handle it. All measurements here use
the ordinary checker. They do not use the private EvalJIT driver.

## The two reads

On Cubical `Relation/Binary/Order/Woset/Simulation.agda` start at
assignment 65,243. The next comparison postpones 9,702 constraints.
The measured transport of a Glue field at origin 14,578 has depth
eight and a fresh variable at level 12. Its consumer enters Glue at
depth nine. Stop immediately after the fibre centre is computed. Also
limit a single large quotation to 1,048,576 active non-leaf table visits
after assignment 65,000 to avoid the earlier memory cliff.

* In `oldedge`, after closing the base, the equivalence read alone spent
  70,448 steps and allocated 484,451,120 bytes **before** hitting the
  limit. The transport had not returned. This is a lower bound.
* In `resedge`, recognize the quoted complementary split, verify both
  record projections and substitute the coordinate and both proofs.
  Reversing the coordinate also swaps the branches. This took just
  66 steps after the base. However, the [field trace](fields.csv) in
  `where680` shows that reading the argument of the enclosing field
  had already spent 50,956,801 steps. Its nested rows overlap.
* In `tightedge`, keep independent captures when closing a saturated,
  visible Glue field. The original endpoint rule now applies, including
  its constant-base check. Glue itself spent 18 steps. The earlier,
  much larger read disappears. No recognizer for inline splits ships.
* In `carryedge`, try the same builder on every field when the path
  primitive is present and demand evaluation is enabled. This saved a
  further 139 steps in the interval and 1,103,021 before it, but adds
  variable-bound scans to unrelated types. Keep the targeted rule.

| Run | Steps from assignment | Bytes allocated in interval | Total retired instructions | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| Original, stopped inside read | ≥51,611,978 | ≥28,438,196,768 | 1,377,025,585,898 | 1,475,035,136 |
| Select after expansion | 51,541,969 | 27,952,233,160 | 1,366,706,549,156 | 1,412,546,560 |
| Close only Glue fields | 576,510 | 105,034,544 | 1,179,725,717,867 | 1,085,440,000 |
| Close all eligible fields | 576,371 | 104,988,256 | 1,165,145,142,959 | 1,161,117,696 |

Compare the two targeted trials that **both returned**. The field
change saved 98.88% of interval steps and 99.62% of interval allocation.
Instructions from process start fell 13.68%. The original run reached
a different stopping point. None of these figures measures completion
of the full file. These are single runs. Bytes are cumulative allocation
deltas at the markers. Instructions and peak RSS cover the whole process.

The [assignment records](assignments.csv) agree through retractions
at all 18 sampled positions on `80a112ac`. Each rolling digest covers
the assignments since 64,621, including a bounded hash of each value.
The two prefix runs stop just after 65,243. Both used 511,213,745
steps. Instructions changed from 1,179,317,464,422 to 1,178,950,425,504
and process allocation rose by 2,674,848 bytes. The [edge records](edges.csv)
show different incoming representation hashes and the same result
hash 826553095 for all completed variants. Hashes check alignment only.

### Integration and the next field

Repeat the original and targeted probes after integrating `d64e236b`.
The number of retractions at 65,243 changed from 4,382 to 4,322, so
compare these two runs separately. The 18 sampled markers agree within
this pair through retractions. `joinedoldedge` reached the same read
limit after 51,611,978 interval steps. `joinededge` returned after
576,510 steps with the same result hash as `tightedge`. Both runs
had 9,702 pending equations on entry. They were already present before
the equivalence selection. The different fuel ceilings were above both
observation points.

The [next two field heads](boundary.csv) in `next522` are a saturated
Glue and the installed four-argument path primitive. Continuing to 522
million steps exhausted the budget at the same origin and solved count.
A separate stack sample of the targeted build at 531 million found
`transport_universe` closing its base in all nine samples after the
first interval, inside ordinary field readback. Sampling took a stack
every fourth time the tick counter crossed a multiple of 524,288.
Bulk charges can skip a multiple. Treat this as localization only.

An exploratory run combined the broad field rule with shared quotation
on universe fallback. A closure with 63 captured cells exceeded the
40-cell limit. The run eventually reached the read limit at 65,243
with 13,116,882,944 bytes peak RSS. Do not widen that policy. The
bounded probes do not establish a worst-case memory bound for the file.

## Equal-output checks

The [scaling fixture](scaling.csv) gives a partial equivalence one
fixed capture and a body with two uses of each successive subtree in
different argument positions. The field also contains a side reading
the fresh point. Hold the extent neutral so that we can inspect the
transported line. After each measurement check the level, base,
extent and the quoted results of applying the line at zero, one and
an interior variable against ordinary abstraction. Both executables
passed all eight heights in each of the four evaluator modes.

| Height | Construction steps before | After | Bytes before | After |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 5 | 25 | 2,392 | 5,072 |
| 4 | 21 | 25 | 10,216 | 5,072 |
| 8 | 261 | 25 | 135,016 | 5,072 |
| 12 | 4,101 | 25 | 2,336,648 | 5,072 |
| 14 | 16,389 | 25 | 8,726,408 | 5,072 |

These are native-mode field costs. The CSV reports setup separately.
Building the input graph uses one shared child at each height and
linear space. Eagerly opening its body reads two copies at the next
height. Keeping this independent closure makes construction constant
in the height for this fixed environment. Demanding its full body
later can still expand the tree. At small heights, the extra checking
costs more than the work saved.

The [completed controls](controls.csv) use uninstrumented builds on
`80a112ac` with and without the production change. Use the medians of
three fresh processes per side and a 100-million-step limit. Output
matched byte for byte on every run.

| Cubical root | Definitions | Instructions before | After | Change | Peak RSS change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Data/Nat/Root | 87 | 18,730,279,530 | 18,757,623,428 | +0.15% | +0.17% |
| HITs/Sn/Multiplication | 113 | 65,614,950,069 | 65,700,710,552 | +0.13% | −0.95% |
| HITs/SmashProduct/Hexagon | 33 | 89,246,497,716 | 89,419,103,962 | +0.19% | −1.10% |

## Replay

Use macOS arm64, OxCaml 5.4.0+ox and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start each experiment
with a separate copy of `80a112ac`, or `d64e236b` for both joined rows.
For the production change copy only
[eval_function.ml](../../../../agda-oxide/semantics/core/eval/eval_function.ml)
from the revision containing this record. Apply the measurement patches
in order to the copy, for example with
`git apply --no-index -p1 --directory="$TREE" "$HERE/probe.patch"`
using a relative tree path. Keep the diagnostic hooks out of production.

| Variant in [runs.csv](runs.csv) | Source change | Measurement patches |
| --- | --- | --- |
| baseline, joined_baseline | None | [probe](probe.patch) |
| inline | [select both fields](inline.patch) | probe |
| where | select both fields | probe, [field costs](where.patch) |
| wide | [all eligible fields](wide.patch) | probe, [stop on return](entry.patch) |
| glue, joined_glue | Production change | probe, stop on return |
| next | Production change | probe, stop on return, [continue](next.patch) |

Build `dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe`.
Use the file path under the Cubical root as `FILE`, including the
`Cubical/` prefix and `.agda` suffix. For each Simulation run use
`stop_at_solved` and a million times `limit_m` from the CSV.

```sh
SOLVE20="$STOP" /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe \
  check --jobs 1 --eval-mode native --diagnostics compact --max-steps "$STEPS" \
  --include "$UPSTREAM" "$UPSTREAM/$FILE"
```

The probe reports [large reads](visits.csv) and [forced stops](limits.csv).
It stops on the requested assignment, the first large read reaching
the ceiling, or the matching transport return after a large read.
The entry patch removes that last prerequisite when the field rule
eliminates the large read. Intentional stops and budget exhaustion
use exit 3. No such row is a successful module check.

For the scaling runs apply only [scaling.patch](scaling.patch) to the
baseline tests on each side. Build and run
`_build/default/agda-oxide/semantics/core/eval_test.exe` with the same
release profile. The fixture emits `tree20` records. Allocations use
`Gc.allocated_bytes` differences around setup and field transport.
