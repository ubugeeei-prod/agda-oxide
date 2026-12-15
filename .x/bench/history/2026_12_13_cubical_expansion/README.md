# Where the first Cubical expansion spends work

At 7104066c, **a first readback can already repeat most of its work**.
In one projected transport in AbGroup, 13,433,324 of 13,857,324
steps fall inside repeated reads of the same value at the same level.
In Woset, the main cost is finding a fresh interval variable before
opening a family. The two checks stop at the same budget for different
reasons. [Decision and next tests](../../../decisions/0981_cubical_expansion.md)

## Costs across successful roots

[155 Cubical v0.9 roots](roots.csv) from the
[coverage inventory](../2026_12_13_package_coverage_63c373f2/README.md)
ran independently with their imports. This weights common imports
repeatedly. Both builds returned the recorded output for every root.
The CLI meter reported 63,227,235 steps and 41,649,121,224 cumulative
allocated bytes. The detailed counters reported 63,154,823 steps.
The aggregate difference is −0.115%, with up to 0.202% per input.
Its cause is unresolved. Use the observed denominator for the following
attributions. Scopes overlap. These are shares of steps, not CPU time.

| Work | Counted steps | Share | Roots above 10% of own steps |
| --- | ---: | ---: | ---: |
| Visiting values for a rigid variable bound | 7,758,844 | 12.29% | 17 |
| Computing nonvariant arguments, including aliases | 3,524,775 | 5.58% | 3 |
| Reading face operands back to syntax | 2,820,086 | 4.47% | 2 |
| Evaluating that syntax in each face environment | 638,524 | 1.01% | 0 |

Slice.Base alone spent 2,016,876 of 4,120,744 observed steps visiting
values for bounds. Cubes, Cubes.HLevels and Cubes.Subtypes account
for 3,304,601 of the nonvariant steps (93.75%). Only three roots
queried the large shared readback table. Charging every small readback
for an elaborate lookup would affect many unrelated checks.

## Isolated changes in input

[Prefix runs](prefixes.csv) use the CLI meter. Differences include
parsing, elaboration and finalization of changed input. Each row is
the median of within-round differences. Alternate the order each round,
with five rounds for the first six rows and two for the rest. Every
prefix and reduced probe succeeded. Times for small changes are noisy.

| Change | Extra steps | Extra CPU seconds | Extra allocated bytes |
| --- | ---: | ---: | ---: |
| Cubes lines 209–215, fillCube1 | 285 | −0.0007 | 187,288 |
| Cubes 216–222, fillCube2 | 10,165 | 0.0015 | 5,726,544 |
| Cubes 223–229, fill3Cube | 54,654 | 0.0237 | 36,635,984 |
| Cubes 230–235, fillCube4 | 427,025 | 0.1462 | 278,404,504 |
| Subtypes 208–211, IsoOver-CubeRelConst₀₁-CubeRelSuc | 951,984 | 0.0676 | 432,581,952 |
| Subtypes 215–218, CubeRelConst₀₁≡CubeRelSuc | 974,810 | 0.0679 | 445,167,288 |
| Woset reduced probe, add fst weq | 29 | −0.0081 | 41,272 |
| Same base, add snd weq | 12,679,901 | 0.4629 | 1,442,031,640 |
| Add a second binding of snd weq | 12,679,901 | 0.4961 | 1,442,027,200 |
| AbGroup.Base 217–220, InducedAbGroupEquiv | 47,371,865 | 8.0924 | 28,467,804,592 |

### Cubes and Subtypes

The eight faces of fillCube4 led to two reads, fourteen reuses and
zero charged steps in the sixteen evaluations of the resulting syntax.
This excludes proof application and comparison. The heavy operand alone
took 404,741 steps, visited 1,315,331 values and entered 243,871 lambda
readbacks. Its table found 44,960 hits in 736,768 lookups. In 674,710
lookups the bounded search inspected all eight slots without a hit.
The observation table below found 138,831 steps under repeated reads
(34.30%). A miss alone says little about the cost of recomputing its key.

The two Subtypes declarations are more expensive in steps than fillCube4
but comparable **together** in CPU time. Subtypes spent 1,062,063 steps
computing nonvariant arguments and 217,352 reading face operands.
A 16-slot observer keyed by definition id within an unchanged conversion
encountered 406,070 steps in repeated nonvariant calls on that root.
It did not return a mask or examine whether each mask could be reused.

## Two unfinished upstream roots

The pinned versions stop earlier at Equiv.Properties:195:74. The
following [single-process checks](checks.csv) and the last four
prefix rows use Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Both full checks ran out of steps at 100 million with exit 3. The
allocation totals measure work before exhaustion, not live memory.

| Root | Allocated bytes | Peak RSS bytes | Main observation |
| --- | ---: | ---: | --- |
| Relation.Binary.Order.Woset.Simulation | 8,981,065,920 | 200,736,768 | 84,774,354 bound visits |
| Algebra.AbGroup.Base | 53,041,040,056 | 1,909,014,528 | 56,026,159 steps inside projected line readbacks |

### Woset

In [argument evaluation](../../../../agda-oxide/semantics/elab/expressions/expression_arguments.ml#L449),
three completed calls on lines 327–328 each spent about 20.19 million
steps, including 17,391,571 bound visits. This is the cost of evaluating
the operand when the codomain needs it. Of 40,115 line openings,
39,241 had no eligible comparison cache. Only 51 additional requests
hit the cache. Looking back at the last 16 openings found 14,310
repeated family identities accounting for 28,608,312 visits, subject
only to equal global and solution counts. This diagnostic condition
cannot establish stability across rollbacks or changes to definitions.
The [small probe](../../../decisions/0939_woset_projection.md) makes
the projection asymmetry reproducible independently of the full root.

### AbGroup

[Projected transport](../../../../agda-oxide/semantics/core/eval/eval_fields.ml#L381)
constructs a line using the recursive evaluator's own
[plain quote](../../../../agda-oxide/semantics/core/eval/eval_readback.ml#L148).
The [later exported quote](../../../../agda-oxide/semantics/core/eval/eval_quotation.ml#L335)
has a separate sharing table. Optimizing only that table misses the
largest projection here.

Four IsAbGroup.isGroup line reads at size 10 each visited 12,759,473
values and spent 13,857,324 steps. The first three precede the
InducedAbGroupPath marker. Together those three account for about 88%
of the extra steps of the completed InducedAbGroupEquiv prefix.
The fourth occurs while checking the path. In **each** read, 96.94%
of its steps fell under repeated reads. Another read of the same
projection spent 596,836 steps with no observed repeat. Even some
5.14-million-visit shared quotations with over 2.55 million exhausted
probe sequences had zero repeats in the observation table.
Projection names and collision counts are insufficient dispatch guards.

## Method and replay

Use OxCaml 5.4.0+ox, release profile, macOS arm64, one worker and one
fresh process per root. The baseline has the two CLI reporting changes
only. Measure CPU and cumulative allocation there. The separate observer
counts operations, changes allocation and keeps diagnostic references.
Elapsed times from the full checks include concurrent builds and are
unsuitable for throughput comparisons.

In a disposable checkout of 7104066c with the pinned Cubical fixture
present, set `UPSTREAM` to the separate Cubical source directory above.
The patches are developer measurements and are excluded from production.

```sh
D=.x/bench/history/2026_12_13_cubical_expansion
git apply --include='agda-oxide/bin/*' .x/bench/history/2026_12_13_evaluator_demand/measurement.patch
git apply "$D/drivers.patch"
dune build --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe .tools/meter.exe
git apply "$D/observe.patch"
dune build --profile release agda-oxide/bin/agx.exe
cp _build/default/agda-oxide/bin/agx.exe .tools/observed.exe
ocaml -I +unix unix.cma .tools/expansion_roots.ml .tools/roots_run .tools/meter.exe .tools/observed.exe
ocaml -I +unix unix.cma .tools/expansion_prefixes.ml .tools/meter.exe "$UPSTREAM" .tools/prefix_run 5
```

For each full root use `/usr/bin/time -lp .tools/meter.exe check --jobs 1 --eval-mode native --include ROOT FILE`
and repeat with the observer for counts. The [selected events](events.log)
are tab-separated. Global registration markers precede installation, so
use prefix differences for whole declarations. Markers contain name,
remaining fuel, global count, origin token, solution count, CPU seconds,
allocated bytes and the counters in [root column order](roots.csv) after
`observed_steps`. Other events start with global count, origin token and
fuel before and after the call.

| Event | Remaining fields |
| --- | --- |
| argument | Source line, column, bound visits |
| face | Face count, observer bytes, observer CPU seconds |
| shared | Visits, hits, level, occupied slots, capacity, compound reads, lambda inputs, exhausted searches, lookups, then the three observation counts |
| line | Projection, fresh level, observer bytes, visits, then the three observation counts |

The last three counts are repeat occurrences, steps under repeats and
visits under repeats. Each read owns a separate table of 4,096 buckets,
each holding the eight most recent completed observations in that bucket.
Match physical value identity and level. Observe actual misses after
the shared table starts. For projected plain quotes at size 10, skip
bare variables, literals and nullary definitions and constructors.
Count nested work only under the outermost repeated read. The observer
always executes the original operation. Eviction, nested evaluation,
and the cost of a real cache preclude interpreting these counts as a
speedup or an exact count of unique nodes.

The recent-family observer stops after 49,999 openings. The nonvariant
observer uses the active comparison and its entry solution count. Both
measure locality. Neither establishes that reusing an answer is safe.
See the [observer](observe.patch) and [workload drivers](drivers.patch).
