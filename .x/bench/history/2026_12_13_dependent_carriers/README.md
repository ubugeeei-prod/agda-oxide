# Declared equivalence carriers and shared captures

The [implementation decision](../../../decisions/1037_dependent_carriers.md)
covers the two ordinary checking changes. The first experiment measures
construction in a closed example. The second locates the next expensive
operation in an unfinished upstream file. The third checks the cost on
completed inputs.

## A carrier with repeated children

Use the `shared_carrier` module from the
[expression tests](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
in `shared_carrier.agda`. Change the numeral in `tower 24 Bool`.
Each step of `tower` passes `Pair A A` to the next step. The small
input describes a tree whose expanded size doubles each time.
Run `check --jobs 1 --eval-mode reference --max-steps LIMIT shared_carrier.agda`.
Use 8,000,000 through depth 18 and 100,000 at depth 24.

| Depth | Previous steps | New steps | Previous allocated MB | New allocated MB |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 13,412 | 12,922 | 7.29 | 7.08 |
| 12 | 21,096 | 12,934 | 10.52 | 7.08 |
| 16 | 143,980 | 12,946 | 62.15 | 7.09 |
| 18 | 537,198 | 12,952 | 227.31 | 7.09 |
| 24 | exhausted | 12,970 | 3,899.62 at failure | 7.09 |

[Single samples](carriers.csv) include process setup. Both variants
reported six definitions through depth 18. At that depth, charged work
fell by 97.6% and cumulative allocation by 96.9%. Only the new build
finished depth 24. Large amounts of syntax work can occur between
charges. The step limit alone gives no allocation bound.

## Woset.Simulation

Use Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.

```sh
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 "$AGX" check --jobs 1 --include "$UPSTREAM" --eval-mode reference --max-steps 8000000 "$FILE"
```

Every [Woset run](woset.csv) ended with resource status 3. On the
original input the previous binary entered a full-context Sigma
assignment at step 4,667,317 for `WosetPath (B ↓ q) (B ↓ p)` at
694:48 (origin 11776). The new binary got through `↓Decreasing` at
697. At declaration completion it retried a postponed equation for
`compWosetEquiv` on line 695. The assignment began at step 5,088,751
(origin 11797) in all four modes. Raising the reference limit to
20,000,000 left each variant in its respective assignment.

Read `assignment_start` as the limit minus the remaining steps on
entry to the failing assignment. Identifiers are build specific.
The observer measured allocation before a full major collection and
live heap after collection at exhaustion. The new build retained
178.84 MB at 8 million and 553.10 MB at 20 million. The two builds
stopped in different operations. Neither a peak memory improvement
nor an end-to-end speedup follows from these runs.

Two temporary source copies isolate the outstanding demands.

- For `objects`, supply `{M = B ↓ q} {N = A ↓ (Iso.inv is p)} {O = B ↓ p}`
  and `{M = A ↓ q} {N = B ↓ (Iso.fun is p)} {O = A ↓ p}` after
  `compWosetEquiv` at 695 and 702 respectively. This reached the
  inverse comparison in `Iso.ret`.
- For `objects_and_inverse`, additionally write
  `invEq {A = (B ↓ (Iso.fun is p)) ≺ A} {B = (B ↓ (Iso.fun is p)) ≺ B} (ex (B ↓ (Iso.fun is p)))`.
  This reached readback. No assignment was active at exhaustion.

## Completed controls

The [five recorded rounds](controls.csv) alternated input and binary
order after round zero. Each check ran in a fresh process with one
worker. The driver checked the exact output path and definition count.
Sum the six wall times within each round before taking the median.
All recorded rounds are included. Other builds overlapped these runs.

| Reference check | Previous ms | New ms | Previous steps | New steps |
| --- | ---: | ---: | ---: | ---: |
| Cubes | 328.604 | 327.096 | 1,542,650 | 1,576,269 |
| Cubes.Subtypes | 159.459 | 163.133 | 1,070,151 | 1,103,780 |
| Slice.Base | 343.180 | 329.343 | 2,119,378 | 2,049,125 |
| Categories.Isomorphism | 158.125 | 158.587 | 1,006,365 | 1,007,798 |
| HLevels | 113.623 | 114.385 | 452,023 | 452,023 |
| Nat.Properties | 191.571 | 193.184 | 443,958 | 443,958 |
| Six checks | 1,301.307 | 1,285.248 | 6,634,525 | 6,632,953 |

Total allocation fell from 3,899,388,008 to 3,805,617,672 bytes,
mostly in Slice.Base. The 1.2% time change is small. Cubes.Subtypes
regressed by 2.3% in time and 3.1% in steps. An early attempt at graph
comparison starting after 256 steps without spacing cost 1,284,742
steps there. The shipped delay is 4,096 steps, then 256 after a miss.
[Mode checks](modes.csv) repeat three successful inputs in all four modes.

The instrumented `joinedbin` checked the [475 upstream roots](../2026_12_13_circle_composition/checked.txt)
in one reference invocation with three workers. All 475 output paths
matched in order. The uninstrumented development build at `a948f9c5`
checked the two [additional roots](../2026_12_13_recursive_fin/checked.txt)
with one worker (Recursive and Recursive.Properties, 0 and 81 definitions).
That build also checked the depth 24 example within 100,000 steps and
returned resource status 3 on the original Woset input at 8 million.

## Builds and replay

Use OxCaml 5.4.0+ox on Darwin arm64. In disposable trees compare
`c4fa8e16` (`previous`) with the same tree plus the production changes
(`joinedbin`). For the completed controls use `8b0cb32f` (`base`) and
the same changes on it (`solved`). This keeps unrelated feature changes
out of each pair. Apply the production diff on the candidate before
instrumentation.

```sh
git diff e7613308 a948f9c5 -- agda-oxide/semantics/core/term.ml agda-oxide/semantics/core/eval.ml agda-oxide/semantics/core/unify.ml agda-oxide/semantics/elab/expression.ml agda-oxide/semantics/elab/quotation.ml | git apply -
```

Use only the CLI and driver from the [meter](../2026_12_13_common_evaluation/measure.patch)
on both sides. Apply only the core hunks of the
[observer](../2026_12_13_woset_assignment/observe.patch) on both sides
for carriers and Woset. In the completed control pair only `solved`
had the extra observer. Its failure reporting stayed inactive.
Leave `WOSET_HEAP` unset outside Woset. Build each executable, save it
under its variant name and run the driver from the workspace root.

```sh
git apply --include='agda-oxide/bin/*' --include='measure.ml' "$METER"
git apply --include='agda-oxide/semantics/core/*' "$OBSERVER"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure 5 reference cubes,sub,slice,iso,levels,nat /path/base /path/solved
./measure 1 reference,cached,native,projection cubes,slice,levels /path/base /path/solved
```
