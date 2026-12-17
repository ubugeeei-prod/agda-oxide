# Share open Glue arguments across sibling faces

[Decision 2431](../../../decisions/2431_glue_readback.md) describes
the validity conditions. The [previous experiment](../2026_12_17_component_bounds/README.md)
found repeated stacks during face substitution. An argument here is
one fixed input to one invocation of `unify_glue`. An image is the
result at one particular face after application to erased evidence.
The probe numbers completed images at origin 15,690 with a solve
count of at least 64,000. All recorded images occur at 65,585.

## Equal progress in Woset Simulation

Use `Cubical/Relation/Binary/Order/Woset/Simulation.agda`. The first
stop is image 48 at level 17. Step counts use the module budget.
Allocation is cumulative. Retired instructions include imports,
instrumentation and shutdown. Each Woset run is a single process
sample. The module remains incomplete throughout.

| Metric | Stock | Retained | Reduction |
| --- | ---: | ---: | ---: |
| Steps in nine repeated images | 3,573,292 | 74 | 99.998% |
| Steps in images 25–48 | 7,828,833 | 4,255,484 | 45.64% |
| Steps from entry to image 25 through return from 48 | 14,264,783 | 10,691,372 | 25.05% |
| Steps since assignment 65,585 | 346,013,483 | 342,440,072 | 1.03% |
| Steps from module entry | 847,688,582 | 843,088,438 | 0.54% |
| Process instructions | 1,357,597,095,038 | 1,340,824,556,717 | 1.24% |
| Allocated bytes | 174,488,963,544 | 172,383,453,832 | 1.21% |
| Peak RSS in bytes | 1,332,150,272 | 1,282,605,056 | 3.72% |

The [image trace](reads.csv) identifies images 29–32, 37–40 and 43
as the expensive repeats. The 21 original readbacks correspond to
images 25–40, 43 and 45–48. The three other images previously took a
shorter path. Skipping work can move a later face across an admission
threshold. Image 44 now also reuses the term, falling from 137 steps
to six. The [large quotation markers](quotations.csv) fall from 54
to 36. A single quotation can cross more than one marker.

All 48 rolling digests agree across stock and the retained policy,
including the input and result hashes, comparison, argument, map,
level, depth and solution counters. The [assignment extract](assignments.csv)
shows selected samples of the 296 matching assignment records.
All comparisons of traces exclude cost fields. Hashes can collide.
These checks complement the direct tests of endpoints and rollback.

## Cost of retaining a result

| Policy at image 48 | Module steps | Retired instructions | Allocated bytes | Peak RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| Stock | 847,688,582 | 1,357,597,095,038 | 174,488,963,544 | 1,332,150,272 |
| All original reads in a multi-map comparison | 843,088,438 | 1,340,803,907,473 | 172,627,033,568 | 1,286,930,432 |
| Minimum 4,096 steps | 844,115,171 | 1,344,613,236,373 | 173,420,036,744 | 1,290,829,824 |
| More than the single tick of a hit | 843,088,438 | 1,340,824,556,717 | 172,383,453,832 | 1,282,605,056 |

The wide version uses ordinary closures and saves original reads
even on a last sibling. The cutoff trial uses four local slots and
waits for a costly quotation. In the retained version a local
closure owns each slot and the original argument. It never saves a
last read. The variants differ in representation as well as admission,
so the allocation difference cannot be attributed to one choice.
The wide version used slightly fewer instructions at this stop.

The [histogram](costs.csv) is a separate run across the whole process,
including imports. Instrument the cutoff trial with its threshold
removed. Count 55,424 saves and 54,236 hits. Of those hits, 31,748
followed a two- or three-step read and 22,202 followed one costing
32–63 steps. Only ten followed one costing at least 4,096. The byte
and step columns for hits repeat the cost of the saved read. They
estimate opportunities and include probe overhead. A fresh read can
have a different cost. Use the matched processes for actual savings.

## Later progress

At 900 million steps both builds reach image 180. A separate matched
pair stops there. All 100 reported image records agree on non-cost
fields, including the rolling digest through the intervening images.
The first 72 images are printed individually. After that the probe
prints expensive images, every thousandth and the requested stop.

| Metric at image 180 | Stock | Retained | Reduction |
| --- | ---: | ---: | ---: |
| Steps in all images | 47,395,056 | 41,661,535 | 12.10% |
| Steps from module entry | 885,287,452 | 878,527,136 | 0.76% |
| Process instructions | 1,386,178,374,372 | 1,356,673,698,254 | 2.13% |
| Allocated bytes | 180,029,740,528 | 176,996,667,560 | 1.68% |
| Peak RSS in bytes | 1,436,729,344 | 1,285,652,480 | 10.52% |

The gap reaches 6,760,316 steps at image 56 and stays there through
180. The [process counters](runs.csv) also cover runs allowed to
exhaust their budgets. With 850 million steps the last printed image
moves from 48 to 56. At 900 million it moves from 180 to 196. The
sparse latter markers give lower bounds. Neither build reaches
assignment 65,586. Both stop at origin 15,690 with 69,981 metas and
eight pending constraints. The additional work makes fixed-budget
costs less useful for estimating savings at equal progress.

### Where the remaining steps go

In the retained 900 million step run, the gap between images 24 and
25 costs 279,485,213 steps. Between 56 and 57 the gap costs another
20,520,865 steps and about 2.94 GB of cumulative allocation. These
gaps exclude the two bounding images. Inspect these intervals with
the [tick probe](intervals.patch) and record a [stack extract](stacks.csv).
All 198 samples contain a lambda comparison.

| After image | Samples | Walking a component | Opening a record line | Other |
| --- | ---: | ---: | ---: | ---: |
| 24 | 66 | 33 | 31 | 2 |
| 56 | 63 | 10 | 25 | 28 |
| 180 | 69 | 13 | 32 | 24 |

Count a free-level traversal only when its visit is the innermost
caller of `Term.tick`. Separate the two paths by the first enclosing
frame outside the walk. The last window ends before image 187 and
can contain unreported images. Count samples at multiples of
4,194,304 remaining steps in the first window and 262,144 elsewhere.
Bulk charges can skip sample points. The counts indicate where to investigate.
They cannot establish exact shares of work. Measure whether the exact bound used while
opening a record line can also discharge component tests under the
same solution state.

## Completed controls

The [raw counters](controls.csv) come from uninstrumented executables.
Use three samples of each build per root, with one job per process
and a 100 million step limit. All 45 checks exit successfully with
the same output per root. Paths below are relative to `Cubical/`.
Compare medians for each metric. Small differences need replication.

| Root | Code | Stock instructions | Retained instructions | Instruction change | Peak RSS change |
| --- | --- | ---: | ---: | ---: | ---: |
| Algebra/Polynomials/UnivariateList/Base | poly | 189,260,862,741 | 188,596,298,863 | −0.35% | −7.89% |
| HITs/SmashProduct/Hexagon | hex | 80,689,097,938 | 80,636,108,925 | −0.07% | +0.24% |
| HITs/Sn/Multiplication | sn | 54,112,060,460 | 53,861,151,905 | −0.46% | +0.47% |
| Data/Nat/Root | nat | 18,957,720,526 | 18,949,892,080 | −0.04% | −0.08% |
| HITs/Join/Properties | join | 40,120,648,809 | 39,930,259,049 | −0.47% | −6.49% |

## Reproduction

Use the pinned OxCaml 5.4.0+ox switch on macOS arm64 with Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`. Stock is
`9add29cca369994e687b2c6ea8b5aefa725b49fc`. Retained adds the changes
to `unify_faces.ml` and `unify_projected_systems.ml` in this decision.
Use a separate copy for each trial. For the wide version apply
[wide.patch](wide.patch) to retained. For the 4,096-step version
apply [cutoff.patch](cutoff.patch) to retained instead.

For Woset only, add the [assignment probe](../2026_12_17_woset_handlers/probe.patch)
then [observe.patch](observe.patch), then the hook for the chosen
variant. The control builds omit these probes.

| Run prefix | Variant | Hook |
| --- | --- | --- |
| old or stock | Stock | [before.patch](before.patch) |
| retained | Retained | [after.patch](after.patch) |
| wide | Wide | [wide_probe.patch](wide_probe.patch) |
| slot | 4,096-step cutoff | [cutoff_probe.patch](cutoff_probe.patch) |
| profile | Histogram | Cutoff build and hook, then [costs.patch](costs.patch) |

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=48 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 850000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For suffix `180`, use `READ28=180` and 900 million steps. Unset
`READ28` for suffixes `850` and `next`. The latter uses 900 million
steps with `SOLVE23=65586`. Otherwise leave `SOLVE23` unset. All Woset
runs exit 3. The requested stops and the module step limit use this same exit code.
No quotation reached the probe's safety stop at 1,048,576 visits. The image trace
keeps the matched 48 rows and the additional records from the longer
runs. R and L are the right and left sides. F and E are the right and
left equivalences. Signs in the map indicate endpoint one or zero.

The `integrated850` and `intervals` diagnostics use the retained changes
on `314bc6ef1`. Run the former at 850 million steps. Add the tick
probe to the latter and use 900 million steps. The corresponding
assignment, image and quotation records agree with `retained850` and
`retainednext` after excluding costs. Empty process counters were
unmeasured.
