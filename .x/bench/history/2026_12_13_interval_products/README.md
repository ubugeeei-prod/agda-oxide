# Interval products and shared arguments

The [decision](../../../decisions/1050_interval_products.md) gives the
guards, limits and remaining costs. Tests used Darwin arm64 with
OxCaml 5.4.0+ox and release builds in reference mode unless noted.
All MB and GB are decimal. Each diagnostic runs in a separate process.
The observers only measure work. They cannot certify a comparison.

## Transport substitutions in Woset.Simulation

On the original processor, count comparisons of two fully applied
lambda families in `unify_transport` at origin 11452 of the upstream
check. Each environment key includes the ambient level. Use the level of
a bare rigid variable and the identifier of a bare nonnegative definition.
Assign an identity number to every other captured value. Thus newly built
but equivalent complex captures can get different IDs. Keep slot order
and the boundary between the two lists. There is no conversion in a key.

| Step limit | Family comparisons | Environment pairs | Syntactic body pairs | Body and environment pairs |
| ---: | ---: | ---: | ---: | ---: |
| 40 M | 30,134 | 1,672 | 34 | 1,676 |
| 100 M | 405,181 | 22,152 | 42 | 22,156 |

[The two observers](substitutions.csv) differ in how they distinguish
bodies. At 40 M there were 30,134 distinct physical pairs. At 100 M
the identity observer saturated, so its 131,072 recorded pairs are a
lower bound. The syntax observer checks structural equality, including
binder metadata, up to 4,096 syntax nodes and depth 512 per body.
It omitted three body comparisons at 100 M. All environment observations
completed. There were only 16 left environments at 100 M. On the Glue
path 152,056 substitution requests used 22 distinct level and face
maps. Including the lambda syntax and its environment gives 76,072 keys.

The identity observer attributes 43,043,066 exclusive steps to comparison
of transport bases at 100 M. The family comparisons use 5,471,343,
the family syntax shortcut 3,906 and explicit face substitution 5,771,856.
Interval form construction and containment use 1,394,720 and 114,286.
The syntax observer also separates partial applications. Its largest
exclusive partial checks include equivImplicitΠCod-fst (13,555,433)
and Equiv.isom-fun (6,645,879). Subtract nested instrumented scopes
within one observer only. Inclusive totals can exceed the run budget.
Both observers retain diagnostic keys and are slow on hash collisions.
Discard their time and heap readings.

## Long interval expressions

[Five alternating pairs](intervals.csv) ran after warmup. For length n
each batch consumes 4,096 / n inputs. Inputs to the separate containment
probes and their reversals are built before the timer. The end-to-end
conversion probe also constructs the second expression on every call.
The checksum checks clause counts, lengths or successful comparisons.
CPU columns are medians in ms per batch. The last columns give allocated
MB at length 4,096.

| Operation | 64 before | 64 after | 4096 before | 4096 after | MB before | MB after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Meet | 0.471 | 0.107 | 18.931 | 0.077 | 202.195 | 0.950 |
| Join | 0.185 | 0.093 | 10.792 | 0.085 | 201.671 | 1.311 |
| Face maps | 0.985 | 0.095 | 58.236 | 0.103 | 202.457 | 1.151 |
| One long clause | 1.499 | 0.045 | 92.486 | 0.093 | 0.0001 | 0.295 |
| Singletons | 1.694 | 0.064 | 100.384 | 0.100 | 0.0001 | 0.590 |
| Pairs with a common literal | 1.830 | 0.100 | 111.652 | 0.141 | 0.0001 | 0.689 |
| Conversion | 4.021 | 0.342 | 229.064 | 0.326 | 404.914 | 3.016 |

The last comparison went from 50,360,315 to 65,537 charged steps.
The join alone went from 8,191 to 20,478 because the former concatenation
left its repeated copies uncharged. Index construction trades extra
scratch for fewer comparisons. These shapes do not exercise the worst
case of overlapping candidates or exponential expansion.

## Inference without an equivalence or composition

The [expression test](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
named `should infer a shared type argument without expanding its solution`
provides `family.agda`. Vary the depth in `tower 18 Bool`. The declaration
`examine : {A : Set} → Wrap A → Bool` needs an implicit type argument.
The two children of a pair are the same smaller type. Every
[check](family.csv) completed with eight definitions at 100,000 steps.

| Depth | Before MB | After MB | Eval entries before | Eval entries after |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 6.86 | 6.86 | 25,010 | 25,010 |
| 12 | 7.76 | 7.75 | 32,702 | 32,702 |
| 16 | 22.04 | 7.99 | 155,594 | 32,715 |
| 18 | 67.65 | 7.99 | 548,816 | 32,716 |
| 20 | 250.10 | 7.99 | 2,121,686 | 32,724 |
| 22 | 979.91 | 7.99 | 8,413,148 | 32,724 |
| 24 | 3899.15 | 7.99 | 33,578,978 | 32,728 |

At depth 24 steps moved from 11,723 to 11,742. Application sites in
renaming fell from 33,555,004 to 518. Internal quotation application
sites rose from 280 to 8,530. Predicate visits fell from 16,777,398
to 4,290. The integrated development build checked the same eight
definitions in all four modes. The regression uses depth 18 with a
24 MB ceiling so that a failure costs much less than the depth 24 case.
CPU seconds for this series are single observations, including startup.

A separate trial removed only the composition shortcut from the earlier
[composition workload](../2026_12_13_composition_objects/README.md).
At depth 20, sharing during solution readback reduced allocation from
569.10 MB to 485.74 MB. The evaluator still entered 6,317,067 times.
Reusing the repeated binary operand cut this to 50,181 entries and
9.46 MB. At depth 24 all 44 CPU samples from a 20 ms profiling timer
were in the negative readback traversal. The last completed child could
be lost after eight probes into the primary table. The retained policy
adds a single fallback entry for this case.

## Completed controls and failed runs

Use [seven paired rounds](controls.csv) after one warmup round. Alternate
the order and start each root in a new process with one reference worker.
Check the exact output path and definition count. For each round sum
the six wall times before taking the median.

| Module | Before ms | After ms |
| --- | ---: | ---: |
| Cubes | 334.312 | 336.359 |
| Cubes.Subtypes | 168.605 | 169.065 |
| Slice.Base | 321.390 | 322.363 |
| Isomorphism | 160.312 | 161.216 |
| HLevels | 119.998 | 119.791 |
| Nat.Properties | 203.913 | 203.037 |
| Six roots | 1307.510 | 1313.991 |

Cumulative allocation moved from 3,709,698,600 to 3,709,972,560 bytes
and steps from 6,752,983 to 6,775,397. The 0.5% time regression is small
and does not demonstrate a general speedup.

Keep [the earlier trials](trials.csv) for resource tradeoffs. The preliminary
baseline also reported interrupted assignments. Both versions in the
seven-round comparison omit this wrapper. The forms trial used the
general product stack even for two literals and used 6,887,843 steps.
Direct handling of two atoms (fast) brought this to 6,775,369. Using
64 rotating overflow buckets in both predicates and ordinary Cubical
quotation (graph) raised Slice.Base allocation to 946.77 MB from 934.02
MB after the interval changes. Reducing solution readback buckets from
1024 to 64 (small) left this at 946.82 MB. Even a separate trial with
two rotating buckets on the new quotation paths allocated 946.52 MB.
The retained single entry used 933.62 MB. Some preliminary samples
overlapped other builds. Treat timings as indicative.

The integrated development executable checked [47 selected upstream
roots](checked.csv) in reference mode with three workers. The batches
included 25 targeted roots and 19 newer roots from [the 496](../2026_12_13_indexed_projection/checked.txt)
and then the three [DunceCap additions](../2026_12_13_dunce_cap/checked.txt).
Both batches returned every expected path in order. This is a subset of
the inventory.

All [Woset runs](woset.csv) returned status 3 for resource exhaustion.
At 100 million steps both had 64,855 solutions and 5,845 globals at
origin 11452. Allocated bytes fell from 24.665 to 23.591 GB and live
bytes after a major collection from 405.55 to 94.29 MB. This compares
interruptions at different operations. At 400 million steps the new
build reached 64,857 solutions, 97.34 GB allocated and 406.04 MB live
at that origin. The temporary reduction does not establish a lower
peak or a time to completion. The integrated development build returned
status 3 at 100 million with maximum RSS 280,150,016 bytes measured by
Darwin `/usr/bin/time -lp`. No default limit changed.

## Replay

Use disposable checkouts rooted at `1b01b8b4`. The release comparison
isolates the two production changes from other commits on main.
For `start` omit the first two diffs. For `retained` apply both.
Set `METER` to [the CLI meter and standalone driver](../2026_12_13_common_evaluation/measure.patch)
and `OBSERVER` to [the heap observer](../2026_12_13_woset_assignment/observe.patch).
Keep the repository fixtures and the upstream Cubical checkout at
`f92da774dd687f717fd0db4e095768e1b73c7a8f` available.
Set `UPSTREAM` to that checkout and `AGX` to the resulting executable.

```sh
git diff 390f8e84 654771ca -- agda-oxide/semantics/core/unify.ml agda-oxide/semantics/elab/expression.ml | git apply -
git diff 10c7a42c e80f8cba -- agda-oxide/semantics/core/eval.ml agda-oxide/semantics/core/unify.ml | git apply -
git apply --include='agda-oxide/bin/*' --include=measure.ml "$METER"
git apply --include=agda-oxide/semantics/core/term.ml "$OBSERVER"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure 7 reference cubes,sub,slice,iso,levels,nat /path/start /path/retained
"$AGX" check --jobs 1 --eval-mode reference --max-steps 100000 family.agda
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 "$AGX" check --jobs 1 --include "$UPSTREAM" --eval-mode reference --max-steps 100000000 "$FILE"
```

Apply [intervals.patch](intervals.patch) and build `probe/intervals.exe`
in the starting tree and with only the interval diff. For the
substitution observer start with the original processor and the CLI meter,
apply the heap observer only to `agda-oxide/semantics/core/*`, then
[substitutions.patch](substitutions.patch). Apply
[identity.patch](identity.patch) on top for the identity variant.
Use a single worker. The probes print counters only at exhaustion.

For the independent volume runs add [volume.patch](volume.patch)
to each timed source tree. Leave `TERM_ORIGIN` unset for the family,
set `TERM_ORIGIN=11452` for Woset. Confirm the counts of definitions,
remaining steps on success and interruption location, depth, solved
count and globals on failure. Take allocations and times from the
builds without volume counters.

- `evaluations`, `applications`, `instantiations` and `lambda_bodies`
  count entries to eval, eval_application, instantiate and apply_body.
- `line_visits` and `line_reads` cover quote_part and quote_node, including
  solution readback. `quote_requests`, `quote_queries` and `quote_reads`
  cover quote_shared entries, nontrivial requests and actual read_back
  entries. `predicates` counts readback_occurs visits.
- `renames` and `mapped` count rename_with and syntax mapping visits.
  Fields ending in `_apps` count selected App construction sites on
  spines, in constructor fields and during mapping. They can include
  unfinished attempts. They measure attempts independently of bytes
  allocated or the number of unique nodes in the final graph.
- `conversion_pairs`, `spine_pairs` and `family_visits` count unify,
  unify_spine and unify_transport entries, including recursive projections
  and general fallbacks. The substitution observer selects only the
  two-lambda case after projection peeling.
