# Reusing checked syntax in Cubical Woset Simulation

[Decision 2458](../../../decisions/2458_body_pairs.md) covers retention
and the retry policy. As in the [preceding experiment](../2026_12_18_copied_bodies/README.md),
one image is one application of a Glue partial element to erased
evidence during face comparison. Each process starts from the same
source root. The module's step limit excludes imports. Process
instructions, allocation and peak RSS include imports, instrumentation
and shutdown.

## Equal work

Stop on return of image 19,728 at origin 15,690. The middle column
adds a 16-pair FIFO. The last column also lowers the minimum delay
following a failed graph check once this table has an entry.

| Measure | Stock | Pairs | Pairs and retry | Total change |
| --- | ---: | ---: | ---: | ---: |
| Module steps | 1,399,969,851 | 1,220,051,061 | 1,197,861,474 | −14.437% |
| Inside images | 266,658,840 | 266,658,840 | 266,658,751 | −89 steps |
| Retired instructions | 1,618,027,800,400 | 1,601,884,546,510 | 1,586,931,849,172 | −1.922% |
| Allocated bytes | 241,475,421,536 | 241,475,387,136 | 239,177,163,656 | −0.952% |
| Peak RSS in bytes | 1,026,097,152 | 1,021,820,928 | 1,027,424,256 | +0.129% |

The 202,108,377 steps saved include 202,108,288 outside images.
Reusing syntax mainly removes walks over existing trees. Retrying
sooner accounts for 2,298,223,480 fewer allocated bytes. The
different ratios for steps and instructions reflect work per tick
and the inclusion of imports. Peak RSS varies across processes.
Two short stock runs range from 1,010,368,512 to
1,014,005,760 bytes.

The [runs](runs.csv) report the largest common prefix against stock
for short traces and prior for long traces. Compare the non-cost
fields of each return, including its index, comparison, slot, level,
face map, solver state, depth and rolling digest of input and result.
Compare the first eight fields after the label in every sampled
assignment. All 280 samples agree. Hashes can collide. These comparisons
cover only the observed prefix.

## Short prefix and repeated matches

Stop at return 2,492. From return 1,108 to return 2,492, each gap
ending in a change of comparison follows a multiple of eight.
Subtract the entry fuel of the next right image from the preceding
left equivalence's return fuel. For bytes, subtract the earlier
cumulative total and the cost of the next image from the later total.
This includes trace output.

| Measure | Stock | Pairs | Pairs and retry |
| --- | ---: | ---: | ---: |
| Module steps | 636,399,954 | 614,164,948 | 612,056,063 |
| Steps between returns 1,108 and 2,492 | 61,571,301 | 48,717,057 | 47,044,962 |
| Steps across the 173 gaps | 32,410,268 | 21,464,214 | 19,787,733 |
| Allocated bytes across the gaps | 1,613,072,528 | 1,613,072,528 | 1,445,496,592 |

The [census](census.csv) counts direct capture checks in stock.
The 173 gaps contain 507,506 attempts and 416,382 comparisons of
distinct syntax objects. No syntax comparison fails in these gaps.
The 6,351 negative graph checks consume 224,747 steps. Outside those
gaps there are also syntax refusals, including 173 at the 4,096-tick
limit in other late gaps.

Divide the key by eight to recover the interval. Zero denotes images,
one the intervals following returns 1 through 1,107, two the 173 new
comparisons and three the other late intervals. The remainder denotes
success without a projection (0), success with one (1), or refusal
at the graph limit (2), at a syntax limit (3), on another syntax
difference (4) or elsewhere (5). A limit classification means that
the walk spent its allowance. Count a tick for a hypothetical hit.
The wide estimate uses 4,096 eight-way buckets. The recent estimates
look back over successful pairs costing at least eight ticks, including
repeated insertions. The five cost bands count successful pairs, ticks
and potential wide savings separately.

[Policy simulation](policies.csv) tries 35 FIFO policies without
reinserting hits. The first three columns are bucket count, pairs
per bucket and minimum admission cost. A hash width of zero scans
one FIFO. Widths 6 and 16 use structural hashes with traversal limits
24 and 40 respectively. Both identities must agree. Simulation
leaves the original fuel and schedule intact, so the savings are
estimates. The 16-pair FIFO with a 64-tick minimum predicts 22,231,355
ticks saved across the short trace. The actual reduction is 22,235,006.
Changes in remaining fuel can affect later probes.

The live 512-pair trial (`buckets`) saves another 2,711,377 ticks over
the initial 16-pair trial (`fifo`) but retires 1,151,143,980 more
instructions. Keep the smaller table.

## Opening the remaining closures

The [first breakdown](phases.csv) uses the small table with the
original retry delay. The [second](remaining.csv) adds the shorter
minimum. Both use the exclusive masks in the preceding experiment.
The sums equal the step difference at every gap. The opening counts for
[pairs](openings.csv) and [retry](retry_openings.csv) group calls
by body hashes and mode. The reason probe records the actual guard
decision before the bodies open. Looking only at the delay afterwards
cannot distinguish a bypass from a miss that just set a new delay.

| Work in 173 gaps | Stock | Pairs | Pairs and retry |
| --- | ---: | ---: | ---: |
| Capture graphs including syntax | 18,064,772 | 7,118,718 | 7,235,321 |
| Lambda openings including filler operations | 10,986,139 | 10,986,139 | 9,407,895 |
| Other spine work | 3,359,357 | 3,359,357 | 3,144,517 |
| Total | 32,410,268 | 21,464,214 | 19,787,733 |

| Reason for opening | Pairs, calls | Pairs, ticks | Retry, calls | Retry, ticks |
| --- | ---: | ---: | ---: | ---: |
| Different binder objects | 1,735 | 159,070 | 0 | 0 |
| Tried a graph check and declined | 6,351 | 4,277,209 | 12,751 | 6,132,642 |
| Delayed | 48,515 | 6,549,860 | 17,204 | 3,275,253 |

Each call opens two closures. Ticks in the last table cover only
those two openings. The shorter delay spends 116,603 extra graph
ticks and saves 1,578,244 opening ticks. Shortcuts higher in the
graph can remove nested comparisons, including ones with different
binder objects. The binder check is unchanged. All 6,132,642 ticks
after a refused graph check occur with identical body objects.
The diagnostic runs agree with their respective short traces
on return fuel. Exclude their allocation totals from comparisons.

## Equal step budget

With 1,400,000,000 steps, stock reaches 19,728 image returns,
pairs reaches 24,872 and pairs with the shorter delay reaches
**25,675 (+30.145%)**. The last return can occur partway through
a comparison. All three exhaust fuel at origin 15,690 with 65,569
solves, 69,965 metas, eight pending constraints and 4,332 retractions
at the last return. None reaches the quotation cap. **Woset remains
incomplete.** Return count measures progress only within this region.

The longer instrumented execution uses 6.982% more instructions,
8.096% more cumulative allocation and 2.238% less peak RSS than stock.
The four plain processes exit 3 with identical standard output and
resource diagnostics. Comparing warm to base without trace code,
instructions rise by 6.970% and peak RSS by 5.305%. These processes
do different amounts of work. The divergent peak readings preclude
a conclusion about memory savings. See the [selected returns](images.csv)
for solver and fuel samples. Bars separate entries of the face map.

## Completed controls

All 60 uninstrumented runs exit zero with identical standard output
for each root. Compare independent medians of three [measurements](controls.csv)
with base. Checked clears both arrays unconditionally, lean skips
both empty writes, and warm also shortens the delay. The last column
is warm peak RSS relative to base. Small differences may include
code layout effects. The comparison does not isolate individual
machine instructions.

| Key | Root under Cubical | Checked instructions | Lean instructions | Warm instructions | Warm peak RSS |
| --- | --- | ---: | ---: | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | +0.128% | −0.047% | −0.044% | +0.329% |
| sn | HITs/Sn/Multiplication | +0.125% | −0.060% | −0.009% | −0.068% |
| nat | Data/Nat/Root | +0.245% | −0.094% | −0.010% | +0.000% |
| join | HITs/Join/Properties | +0.145% | −0.036% | +0.019% | −0.107% |
| poly | Algebra/Polynomials/UnivariateList/Base | +0.092% | +0.000% | +0.011% | +0.030% |

## Reproduction

Use fresh trees on macOS arm64 with pinned OxCaml 5.4.0+ox and
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
The three sources are stock (`2aa0edbf97c98666816b285118ec04daea945774`),
pairs (`e312f4149f6e52c7add33cc684465004d6ef3ebb`)
and pairs with retry (`66afd274fca852968f396af05112fa80c3055cd5`).
The [retry patch](early.patch) on pairs gives the last version's
executable change before the comment and test update.

1. For traced processes apply [assignment logging](../2026_12_17_woset_handlers/probe.patch),
   [observation](../2026_12_18_glue_readback/observe.patch),
   [return](../2026_12_18_glue_readback/after.patch) and
   [dense logging](../2026_12_18_level_visits/dense.patch) in order.
   Use [wide logging](../2026_12_18_copied_bodies/wide.patch) as well
   for all runs past 2,492 and the short runs prefix, early and
   clear_short. Use `READ28=2492` for short runs, `19728` for the
   equal-work comparison and `32768` to exhaust the fuel budget.
2. For stock use stock (or repeat), long and prior respectively.
   For pairs use prefix, equal and fuel. For retry use early, retry
   and progress. For clear_short, clear_long and clear_fuel apply
   the [unconditional cleanup](clear.patch) to pairs.
3. For the initial short trials apply [fifo](fifo.patch) or
   [buckets](buckets.patch) independently to traced stock. For the
   diagnostic census apply [census](census.patch) to traced stock.
   For policy also apply [simulation](simulate.patch). For each
   interval sum the rows by outcome. In each policy row the 35
   entries starting at index 14 are saved ticks and the following
   35 count insertions in policy order. Index zero follows the key.
4. For residual use traced pairs with unconditional cleanup and
   dense logging. Apply the preceding experiment's
   [phases](../2026_12_18_copied_bodies/phases.patch), replacing
   the context line `captures = [||];` with `body_pairs = [||];`.
   Then apply [after](../2026_12_18_copied_bodies/after.patch) and
   the [opening census](../2026_12_18_copied_bodies/census.patch).
   For reasons add [guard decisions](reasons.patch). For remaining
   use the same diagnostic patches on traced retry without the
   cleanup patch. Group `reason37` by the first field (binder 0,
   miss 1, delayed 2), summing the second. The last fields indicate
   identical bodies and the free slot mask.
5. For plain runs and controls omit all tracing and both probe
   variables. Base is stock, checked adds unconditional cleanup
   to pairs, lean is pairs and warm includes retry. The checked
   Woset row is clear_plain. For controls replace the final path
   below with each root followed by `.agda` and use 100,000,000 steps.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=19728 SOLVE23=65586 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Woset exits 3 on fuel exhaustion or the requested cut. Empty process
counters in the run table were not measured. Trace counts are zero
for plain processes. Diagnostic allocation includes instrumentation.
