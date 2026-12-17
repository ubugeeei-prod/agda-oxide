# Short-circuit component bounds after a solve

[Decision 2415](../../../decisions/2415_component_bounds.md) covers the
ordinary evaluator. Use the release build with pinned OxCaml 5.4.0+ox
on macOS arm64. Each check uses one job in a fresh process and the
Cubical checkout at `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Report steps for the root and retired instructions for the whole
process including imports. Peak RSS and cumulative allocation have
different lifetimes. No run of Woset Simulation completes the module.

## Matched comparison

The [assignment probe](../2026_12_17_woset_handlers/probe.patch) from
[the previous study](../2026_12_17_woset_handlers/README.md) counts
writes to the solution store. Record non-nested walks at origin
15,690 after at least 65,000 assignments with a disabled shared table.
All sampled walks are in `F/IsSupremum` at 65,585 assignments. Count the
same set of calls even if the warmup defers short-circuiting. Include
their visits and any nested work exactly once. Stop after test 25,000.

| Metric | stock | warm | Reduction |
| --- | ---: | ---: | ---: |
| Steps inside the 25,000 tests | 163,629,143 | 50,809,420 | 68.95% |
| Steps since assignment 65,585 | 296,846,555 | 184,026,832 | 38.01% |
| Steps from module entry | 798,527,194 | 685,701,931 | 14.13% |
| Allocated bytes since assignment 65,585 | 8,743,459,376 | 8,740,898,696 | 0.03% |
| Process instructions | 1,298,623,136,904 | 1,222,909,925,006 | 5.83% |
| Process peak RSS in bytes | 988,282,880 | 972,554,240 | 1.59% |

The [walk samples](walks.csv) compare the first call and every
thousandth through the stop. All 26 agree on the rolling digest
of size, depth, decision and bounded input hash, 3,029 negative
answers in total, and the solver state fields. Of the module savings,
5,540 steps precede the last assignment. All 296 assignment samples
agree on the non-cost fields, including the rolling digest. The
[assignment extract](assignments.csv) retains selected checkpoints.
All ten quotation markers agree in visits, origin, assignment count,
depth, level and hash. The hashes are diagnostic and may collide.
The Agda model covers the bound comparison only. The
[process counters](runs.csv) include the probe and shutdown. Each
Woset process is a single sample.

## Completed controls

Each entry is below `Cubical/`. The [controls](controls.csv) use
uninstrumented builds except for the three allocation probes ending in
`bytes`. Both main builds check all five roots with byte-identical
summaries. Compare medians of three samples except for a single pair
on Join. Small changes do not establish general speed differences.

| Root | Code | Definitions | stock instructions | warm instructions | Change |
| --- | --- | ---: | ---: | ---: | ---: |
| Data/Nat/Root | nat | 87 | 18,927,424,136 | 18,953,700,185 | +0.14% |
| HITs/Sn/Multiplication | sn | 113 | 54,062,917,992 | 54,108,439,720 | +0.08% |
| HITs/SmashProduct/Hexagon | hex | 33 | 80,620,721,005 | 80,823,065,273 | +0.25% |
| HITs/Join/Properties | join | 120 | 40,101,746,290 | 40,203,902,512 | +0.25% |
| Algebra/Polynomials/UnivariateList/Base | poly | 92 | 188,380,831,148 | 188,501,073,547 | +0.06% |

### Representation and admission

A [separate limit](separate.patch) in addition to the live flag
(`cut`) saved the same steps inside the tests. It raised cumulative
process allocation at the stop by 25,602,016 bytes. Median peak RSS
on the polynomial control rose 11.30%. Using one [query](early.patch)
for both choices (`query`) reduced the peak increase to 7.25%.
A [nullable ceiling](ceiling.patch) (`flat`) gave 1,196,359,680 and
1,197,965,312 bytes on two checks. None of these variants waited
for the capture threshold.

| Polynomial control | Median peak RSS in bytes | Separate probe allocation in bytes |
| --- | ---: | ---: |
| stock | 1,114,406,912 | 29,354,396,368 |
| cut | 1,240,317,952 | 29,359,391,512 |
| query | 1,195,163,648 | 29,354,219,032 |
| warm | 1,115,701,248 | |

The probes do not establish a cause for the peak increase. In the
retained variant (`warm`), defer the component query until the existing
capture threshold. This brings median peak RSS to within 0.12% of stock
while preserving the measured Woset savings.

## Fixed step budget

Allow each run to continue to the 850 million step limit. All three
variants still exhaust the budget at origin 15,690 after 65,585
assignments with 69,981 metas and eight pending constraints. Compare
progress within this assignment using the last complete thousand and
the number of [quotation markers](quotations.csv). A single sharing
table can cross multiple powers of two starting at 131,072 visits.

| Metric | old850 | warm850 |
| --- | ---: | ---: |
| Last sampled component test | 25,000 | 38,000 |
| Quotation markers | 10 | 54 |
| Retired instructions | 1,329,471,993,173 | 1,359,413,791,565 |
| Allocated bytes | 170,617,930,752 | 174,625,651,808 |
| Peak RSS in bytes | 982,614,016 | 1,370,521,600 |

At the same limit the new process visits more quotations, spends 2.25%
more instructions and allocates 2.35% more bytes. Peak RSS grows 39.48%.
The first ten markers and first 26 component samples still agree on
non-cost fields. The additional work includes the period after test
38,000 with 23,980,977 steps left. A comparison at the same limit
cannot establish the cost of a completed check.

## What can the producer tell us?

The [additional probe](recent.patch) measures the existing lookup
over eight recent captures of a nested lambda once it has at least
eight captures. On a physical match, credit the completed outer
component test minus one step. A lookup before the test would save
only 4,932 steps across 1,584 matches on this path, even before
charging extra lookups on misses. This covers the existing window
only. Defer extending that search or storing more metadata.

With at most 21 million steps left, take the first five stacks at
262,144 visits. All five contain the following calls from the
outermost comparison shown to the read of the field.

```text
unify_transport / unify_spine / unify_argument / unify_lambdas
unify / unify_glue / walk / at / substitute_faces.read
Eval.quote / quote / read_back.apply_fields / share_read
```

The samples have 16,228,581, 15,831,816, 15,435,337, 15,038,572
and 11,439,989 steps remaining. In the first four samples the hashes
alternate between 346873022 and 123308023. Both repeat after exactly
793,244 steps. Each sample passed through the fallback after
`Faces.glue_field` in `unify_glue`. Test whether repeated face
substitutions can avoid that readback. The hashes and stacks alone
establish neither equal faces nor reusable results.

## Reproduce

Use a separate checkout for each variant. Start from
`30274c600c9b66ee9b5b9002c6232d1abbeb8e42` for `stock` (`old` in
the Woset rows). For `warm`, apply only the changes to
`agda-oxide/semantics/core/eval/eval_function.ml` and
`eval_limits.ml` from the component bound change. The measured
version precedes a formatting-only line wrap. To replay a discarded
variant, apply exactly one of the three representation patches above
to the formatted `warm` sources.

For the instrumented rows, apply the assignment probe linked above
first, then [before.patch](before.patch) to stock or
[after.patch](after.patch) to the other builds. Apply `recent.patch`
last for `recent850` only. For `combined850` use the formatted
implementation on `0d7cb2217` with the assignment and after probes.
For `integrated850` repeat on `6feea7a20` after two elaborator changes.
These diagnostic reruns agree with `warm850` on all 296 assignment
samples, 39 component samples and 54 quotation markers excluding
costs. Empty columns indicate unmeasured counters.

Build inside each tree with the pinned switch and set `UPSTREAM` to
the Cubical checkout. Leave `SOLVE23` unset.

```sh
dune build --root . --profile release -j 4 agda-oxide/bin/ag2o.exe
CUT27=25000 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 850000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Rows ending in `25` use the synthetic stop above. Unset `CUT27` for
the `850` rows. Both modes exit with code 3. No run reached the
probe's separate safety stop at 1,048,576 quotation visits. For each
control use its path from the table with an `.agda` suffix and
`--max-steps 100000000`. Run the `bytes` controls with the same
instrumentation as the corresponding Woset build and no synthetic stop.
