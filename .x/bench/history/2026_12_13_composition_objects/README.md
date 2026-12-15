# Composition objects, telescope uses and face environments

The [decision](../../../decisions/1042_composition_objects.md) describes
the scope and fallback conditions. Measurements used Darwin arm64 and
OxCaml 5.4.0+ox. All sizes below are decimal. Runs overlapped other builds
and upstream checks. Timings are indicative. Cumulative allocation, the
live heap at one point, and maximum resident size answer different questions.

## Repeated scans

Run [the probes](probes.patch) in disposable source trees. At each
length n the probes run 131,072 / n iterations, keeping the total
number of input positions fixed. The telescope probe includes index
construction every time. Each occurrence query returns one positive per
iteration. The face probe checks each endpoint before timing.

| CPU ms per batch, median of three | 512 before | 512 after | 4096 before | 4096 after |
| --- | ---: | ---: | ---: | ---: |
| [Rigid application](traversal.csv) | 27.55 | 0.87 | 200.19 | 1.16 |
| [Pi telescope](traversal.csv) | 84.80 | 0.94 | 670.40 | 0.99 |
| [Face environment](faces.csv) | 155.19 | 0.49 | 1278.72 | 0.62 |

The original per-batch time grew with n even though each batch covered
the same number of positions. The new scans are linear for these shapes.
For 32 iterations at 4096, rigid allocation remained at 80 bytes per
batch. The telescope went from 80 to 1,052,752 bytes and the face probe
from 6,293,072 to 6,424,656 bytes. The extra scratch is bounded.

[Long calls](long_calls.csv) include parsing and checking 100 definitions
calling a function of the given arity. Both variants checked 101
definitions total. At 384 arguments, median process CPU fell from
37.76 to 20.10 ms with identical 39,605 charged steps. Allocation rose
from 53.21 to 53.53 MB. All three pairs are retained, including the slow
last candidate sample. At 1024 the initial single-declaration input
already exceeded a checker resource limit.

## Composition

Use the projection case from the
[expression tests](../../../../agda-oxide/semantics/elab/expressions/expression_test.ml)
in `composition.agda`, omitting the unused postulate `backward`.
Vary the numeral in `tower 18 Bool`. Check with one reference worker and
100,000 steps. Every [sample](composition.csv) reports nine definitions.
The argument to the local equivalence producer supplies the middle
object. The last proof is the constructor `rel`.

| Tower depth | Previous allocated MB | New allocated MB |
| ---: | ---: | ---: |
| 8 | 7.14 | 6.99 |
| 12 | 9.21 | 7.00 |
| 16 | 42.17 | 7.01 |
| 18 | 147.56 | 7.02 |
| 20 | 569.09 | 7.02 |
| 22 | 2255.21 | 7.03 |
| 24 | 8999.66 | 7.03 |

At depth 24, charged work only moved from 12,082 to 12,063 steps.
The avoided tree construction takes place between charges. The regression
test uses a 40 MB allocation ceiling at depth 18 as well as a step bound.
The test also checks the inverse direction, changed endpoints, a changed
middle, an explicit hidden argument and two unresolved operands.

## Woset.Simulation

Use unmodified Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
Every [Woset sample](woset.csv) ended with resource status 3.

- The starting build stopped in full-context assignment 69132 at origin
  11797 on the retry of `compWosetEquiv` at 695. The assignment began
  with 2,909,257 steps left out of 8,000,000.
- In a diagnostic build both calls at 695 and 702 recovered their three
  objects, in opposite equivalence directions. The composition-only
  change reached face readback in the enclosing proof at origin 11452.
  Both copatterns had been checked by then. The diagnostic counters
  depend on the tree and do not certify declaration admission.
- With face restriction, all four modes reached origin 11452 with
  64,756 solved slots and 5,845 globals at 8 million steps. Reference
  reached origin 11570 at 20 million. At 100 million, a later retry at
  11452 was still comparing transport spines and had 64,855 solved slots.
  A separate cache of completed comparisons with unchanged entry solutions
  did not move this retry. It was dropped.

At 8 million the two reference processes stopped at different operations.
The starting and optimized processes retained 178.81 and 89.16 MB
respectively after a major collection. At 100 million the optimized
process retained 405.55 MB and had allocated 24.74 GB. The uninstrumented
development build also returned status 3 at 100 million. Darwin
`/usr/bin/time -lp` reported 731,512,832 bytes maximum RSS on this run.
These are localization results. Completion time is still unknown.

## Completed controls

The driver compares the exact checked paths and definition counts.
Each check has a fresh process and a single worker. Discard round zero,
alternate order, retain all subsequent rounds and sum elapsed time
within each round before taking the median.

Across [five paired rounds for all three changes](all_controls.csv),
total median wall time fell by 2.0%, total allocation fell by 2.6%
and charged steps rose by 1.7%. Most of the allocation improvement
came from Slice.Base. A higher step count there includes the explicit
work to establish that captures are independent of a face variable.

| Module | Before ms | After ms | Before steps | After steps |
| --- | ---: | ---: | ---: | ---: |
| Cubes | 363.724 | 361.131 | 1,577,274 | 1,576,957 |
| Cubes.Subtypes | 177.018 | 176.282 | 1,104,529 | 1,104,080 |
| Slice.Base | 361.884 | 344.610 | 2,052,146 | 2,190,590 |
| Isomorphism | 177.096 | 173.539 | 1,009,054 | 984,818 |
| HLevels | 126.859 | 127.400 | 452,684 | 452,351 |
| Nat.Properties | 221.974 | 219.500 | 444,187 | 444,187 |
| Six checks | 1427.175 | 1398.736 | 6,639,874 | 6,752,983 |

The two totals for allocation are 3,807,424,944 and 3,709,531,568 bytes.
Nat.Properties allocated an extra 1.73 MB. The incremental pairs below
separate the effects of the indexes and face handling.

- The [linear scans alone](linear_controls.csv) used three rounds on
  the initial checkout. Median total time moved from 1.2683 to 1.2603 s
  at identical charged work. Allocation rose by 9.31 MB.
- In the [early face trial](early_faces.csv), inspecting small closures
  brought total work from 6,639,874 to 7,025,231 steps. We kept a
  [delayed trial](delay.csv) with 6,752,983 steps. The [first indexed
  build](controls.csv) retained that count. HLevels took 168.9 ms
  against 157.0 ms in this busy run.
- The [final pair after the linear scans](paired.csv) also deferred
  building the face environment on a successful substitution. Median
  total time moved from 1.4470 to 1.4110 s and allocation from 3,816,739,504
  to 3,709,531,568 bytes. Slice.Base accounted for 89.22 MB of the
  saving. Its steps rose from 2,052,146 to 2,190,590. Cubes took
  365.5 ms against 364.2 ms. Treat small time differences as noise.

The instrumented `delay` candidate checked all
[477 upstream roots](../2026_12_13_recursive_fin/checked.txt) in
reference mode with three workers. All paths matched in order.
The integrated development build checked the five
[additional roots](../2026_12_13_loop_adjunction/checked.txt) separately.
A serial invocation of all five shared a step budget, finishing
Conat.Bounded and Codata.Everything (90 and zero definitions) before
exhausting it on Pushout.Base. Running the remaining three together
with two workers and individual budgets checked Pushout.Base,
Wedge.Base and Susp.LoopAdjunction (48, 20 and 40 definitions).

## Replay

For the occurrence and long-call controls use `3bfeecff` and the same tree
with the production changes in `a9045440`. Later pairs use the same
processor as `061a328b` (`initial`), then `a9045440` (`prev`), then the
production changes of `8b472e2c` (`levels`) and `ee977721` (`finalbin`).
Apply only the production hunks to avoid unrelated feature work in the
intervening commits. Both variants of every CLI pair have the same
[meter](../2026_12_13_common_evaluation/measure.patch) and
[observer](../2026_12_13_woset_assignment/observe.patch). Leave out the
forced stop in the meter and the elaborator changes in the observer.
Set WOSET_HEAP only for the failure measurements.

```sh
git diff 061a328b a9045440 -- agda-oxide/semantics/core/term.ml agda-oxide/semantics/elab/heads.ml agda-oxide/semantics/elab/expression.ml | git apply -
git diff cbda3148 8b472e2c -- agda-oxide/semantics/elab/expression.ml | git apply -
git diff 8b472e2c ee977721 -- agda-oxide/semantics/core/unify.ml | git apply -
git apply --include='agda-oxide/bin/*' --include='measure.ml' "$METER"
git apply --include='agda-oxide/semantics/core/*' "$OBSERVER"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
./measure 5 reference cubes,sub,slice,iso,levels,nat /path/initial /path/finalbin
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
WOSET_HEAP=1 "$AGX" check --jobs 1 --include "$UPSTREAM" --eval-mode reference --max-steps 8000000 "$FILE"
```

Run the driver from the repository root. For the tower and Woset
diagnostics, `delay` already has the face restriction guard. It predates
the byte index. `indexed` also has the index. It still allocates the
face environment eagerly on a hit. The late change retained the same
Woset origin, depth, solved count and globals at 8 million with
2,424,540,520 bytes allocated and 89,156,728 live. The face probe
compares the two environment builders directly.

For the probes, apply `probes.patch` and build the relevant targets
under `probes/` with the same release profile. For the pre-index
occurrence probe remove `let uses = telescope_uses head steps in` and
replace `uses_argument uses t` with `free_in 0 t`. Generate each long
call file with `long_call.exe N > long_call.agda` and run
`agx check --jobs 1 long_call.agda`. The command-line controls use
the default 100 million steps unless specified above.
