# Function transport with and without a dependent result

[Decision 2445](../../../decisions/2445_line_arguments.md) records the
layout, the bounded dependency test and the scope of the proofs.
Compare steps and retired instructions. The machine also runs other
workloads. Each Woset row is a fresh release process. Process totals
include imports, the probes and exit. Steps come from module fuel.

## Cubical Woset Simulation

Stop on return from Glue image 2,492 at origin 15,690. Each image
applies a face argument to erased evidence. The integrated comparison
uses the same elaborator on both sides.

| Metric | Original | Retained | Change |
| --- | ---: | ---: | ---: |
| Module steps | 1,138,833,054 | 1,119,329,927 | −1.71% |
| Steps inside images | 69,919,818 | 64,956,588 | −7.10% |
| Steps between returns 1,108 and 2,492 | 347,915,610 | 337,389,880 | −3.03% |
| Retired instructions | 1,427,982,054,511 | 1,411,188,479,943 | −1.18% |
| Cumulative allocated bytes | 235,222,800,384 | 231,898,341,544 | −1.41% |
| Peak RSS in bytes | 1,444,282,368 | 1,461,714,944 | +1.21% |

Of 19,503,127 steps saved, 4,963,230 are within image hooks.
Peak RSS rose here and fell in the initial trial. The experiment
does not establish a reduction in peak memory.

With **1,400,000,000 steps** on both sides, the last completed image
advances from 3,480 to 3,576 (+2.76%). Process instructions fall
0.82% and allocated bytes fall 0.71% at this different stopping
point. Both exhaust fuel at origin 15,690 with 65,585 solves,
69,981 metas and eight pending constraints. Woset remains incomplete.

The matched runs agree on all 2,492 common records. The fixed-budget
pair agrees on all 3,480 common records. Compare image, comparison,
slot, level, face map, depth, solver state and rolling digest of input
and output. All 296 assignment samples agree on non-cost fields.
Hashes can collide. These are progress checks. See [process totals](runs.csv),
[image extracts](images.csv) and [assignment extracts](assignments.csv).
A vertical bar separates face entries in the CSV.

## Isolate the work

The [construction census](construction.csv) from process start to the
same image counts 352,060 function transports. All are fibrant with
unique inference, no capture or rewriting. The sum of context sizes
is 9,871,482. Two appends therefore copy 19,742,964 cons cells. No
context here reaches 64 variables. The [use census](usage.csv)
shows a more important cost. Before instantiation the bounded mask
can exclude the argument in 332,737 calls (94.51%). It excludes the
argument in the quoted syntax too for 332,736 of those calls.

| Variant against initial stock | Step delta | Instructions | Allocation | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| thin | +34,598 | −0.133% | −0.117% | −6.261% |
| wrap | −8,947,628 | −0.167% | −0.206% | +0.656% |
| gap | −8,992,622 | −0.200% | −0.210% | −12.779% |
| bare | −8,947,628 | −0.168% | −0.202% | +0.583% |
| skip | −19,503,127 | −1.208% | −1.402% | −5.247% |

- [Thin](thin.patch) removes the outer list from the filler and the
  result with an already closed family. Only the first change reaches
  this workload. The net step count rises slightly.
- [Wrap](wrap.patch) also closes the ordinary codomain separately.
  [Gap](gap.patch) instead reserves a slot when reading back outer
  variables. It has a small advantage here but adds a test in shared
  quotation and a second layout for observed reads.
- [Bare](bare.patch) also checks for a quoted result consisting of
  one variable. It saves no additional steps over wrap.
- [Skip](skip.patch) checks the original slot mask before instantiating.
  It uses wrap for dependent results. For independent results the
  trial supplies a fresh variable, while the retained code supplies
  the erased argument. Both quote under the point alone. Removing
  the application saves 10,555,499 more steps than wrap.

A separate [base demand census](demand.csv) on skip finds zero bases
that are lambdas with a provably unused argument. Evaluating the
initial filler still spends 3,708,767 steps in total. This is a local
test of the base value and its mask. It cannot decide demand inside
a neutral function or a deferred call.

## Completed controls

Use the median of three [unprobed checks](controls.csv) for each
integrated build and root. All 30 exit successfully and match stdout
byte for byte for each root. The 15 initial stock samples also match.
Small instruction differences can include code layout effects.

| Key | Root under `Cubical/` | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | −0.039% | −4.70% |
| sn | HITs/Sn/Multiplication | −0.647% | −5.12% |
| nat | Data/Nat/Root | +0.032% | −0.09% |
| join | HITs/Join/Properties | +0.023% | +1.69% |
| poly | Algebra/Polynomials/UnivariateList/Base | +0.088% | −1.27% |

## Reproduction

Use the pinned OxCaml 5.4.0+ox on macOS arm64. Set `UPSTREAM` to
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Use separate trees for each variant.

- Initial stock is `b4942cba20d82d258611bff7030ff95205bfacfc`.
  Apply each trial patch separately to stock.
- Integrated stock is `52bcdd1b3ea3f0f9f3f4660d2eed3c60a96eace5`.
  The retained build adds the production change from
  `7b4fbb64e78df99d0ebc2570a155bd9e78c5170d`. These are
  mergedStock and mergedKept in the matched Woset measurements.
- For Woset apply [assignment markers](../2026_12_17_woset_handlers/probe.patch),
  [image hook](../2026_12_18_glue_readback/observe.patch),
  [Glue instrumentation](../2026_12_18_glue_readback/after.patch)
  and [dense logging](../2026_12_18_level_visits/dense.patch) in order.
  For prior and more add [progress](../2026_12_18_identity_environments/progress.patch)
  to the integrated pair and use `READ28=4096`.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

All Woset runs exit 3 at the requested image or fuel limit. None
reaches the single-quotation safety stop. For controls omit patches
and probe variables, change the root, append `.agda` and use
100,000,000 steps. The control labels are base for initial stock,
combined for integrated stock and kept for the retained change.

### Diagnostic patches

Use only for counting. Report cumulative values at images 1, 180,
1,108 and 2,492. The three diagnostic runs match their corresponding
traces on image digests, fuel and sampled assignments. Exclude their
process costs.

- Apply [census](census.patch) or [usage](usage.patch) separately to
  instrumented initial stock. Construction kind is four times the mode
  (unique 0, lossy 1, marked 2), plus two for interval and one for a
  retained family. Size bins count calls. Observed means either capture
  or rewriting.
- Usage kind is four times the source mask class plus the quoted
  class. Zero excludes the argument, one includes it and three means
  an unknown mask. For the quoted class only, two records an unknown
  mask with no argument found by a separate full occurrence check.
  The extra occurrence checks are confined to this diagnostic.
- Apply [demand](demand.patch) after skip on instrumented integrated
  stock. Kind adds two if the codomain mask may read the argument
  and one if the base is a lambda whose mask excludes its argument.
  Start steps measure only applying the filler at the initial endpoint.
