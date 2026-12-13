# Suspending applied record families

[Decision](../../../decisions/1200_suspended_record_families.md) · [Checkpoints](checkpoints.csv) · [Five pairs](assign.csv) · [Threshold trials](thresholds.csv)

Use the pinned OxCaml 5.4.0+ox release build on Darwin arm64 and
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`. The affected input
is `Cubical/Relation/Binary/Order/Woset/Simulation.agda`. All Woset
measurements below use one worker. Other checks shared the machine.

## Matched work

Compare `a18f6fcb` with `ddd0d3fb` in reference mode. Both include
the upstream [line readback change](../2026_12_14_transport_readback/README.md).
The disposable observer logs returns from retried equations before
collecting the heap. All numbers are cumulative through that return.

| Return | Origin | Solved / metas | Pending | Before steps | After steps | Before GB | After GB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Guard | 11452 | 64844 / 69283 | 12 | 122,473,570 | 84,236,622 | 29.117 | 24.864 |
| Assignment | 11452 | 64846 / 69283 | 32 | 223,365,078 | 149,969,080 | 54.416 | 46.472 |
| Later assignment | 11577 | 64879 / 69284 | 65 | 596,491,529 | 390,570,882 | 148.933 | 127.493 |

The first assignment at level 10 solves two metas. Across five pairs
in alternating order the median process CPU time falls from 17.439 to
13.212 seconds (24.2%). Every run has the same counters for its build.
The live bytes after full collection change from 110,027,200 to
110,027,264. At the later level-9 assignment the live bytes change
from 847,829,296 to 847,829,360. The table reports cumulative allocation
in decimal GB. Neither statistic measures peak RSS.

The full file still exhausts 650 million steps with status 3 in
reference mode on the initial combined build and native mode on the
integrated build. The checkpoints do not establish that the remaining
goals can be discharged. Do not compare total allocation at exhaustion
as if both builds had processed the same equations.

## What changed

A separate [family trace](families.patch) on `492f615b` stops after the
guard. At origin 11452 it records 419,126 openings of
`Cubical.Foundations.Equiv.Base.γ` to `Agda.Builtin.Cubical.Equiv.isEquiv`.
The inclusive opening cost is 27,775,467 steps, of which 23,989,448
are spent finding a fresh point. Another 776,341 explicit lambdas with
an applied Σ body use 3,115,593 bound steps. The guard inspects the
current tree and head, with no dependency on these names.

The [exploratory rows](checkpoints.csv) show why the changes travel
together. On `492f615b`, bypassing hashes on simple leaves (`leaves`)
barely changes allocation. Adding precise open-level masks (`level`)
or comparing shallow copies (`copies`) to that trial increases it.
A lambda-only guard (`record`) saves 19.65M steps through the later
return. On `7f9d2f98`, the full guard (`named`) reduces steps but
increases allocation from 148.93 to 164.02 GB. Shorter comparisons
can miss the old admission threshold. Halving the wait after a failed
capture test (`capture128`) does little. Lowering the admission cost
to 2,048 (`earlier`) or 1,024 (`read1024`) still leaves extra work.

The [parameter sweep](thresholds.csv) varies the admission cost, delay
to first inspection and entries per bucket on `7f9d2f98`. All rows use
32 buckets. A disposable build reads those values from the environment,
including the delay at each inspection. This adds allocation. Compare
like instrumented rows separately from the fixed build. With the
4,096-step delay and 2,048-step minimum the policy alone takes
208,633,797 steps to the first assignment. Including the guard takes
149,969,080. Deferring the opening at a projected function field as
well (`projection`) saves only 222,865 more steps. Doubling table
capacity saves a further 4.19M steps over the guard but retains more
pairs. In the fixed builds, changing 32 buckets of four (`trim`) to
16 of eight (`balance`) slightly increases steps through the later
assignment. Keep the original capacity and lookup width.

## Completed checks

[Seven paired rounds](pairs.csv) follow a warm-up with alternating
binary and input order. These builds use `7f9d2f98` and the same tree
with the runtime diff of `ddd0d3fb`. Both have only the CLI meters.
Require successful output for each path and its definition count.
Compute the median of the six-root totals per round.

| Reference | Wall seconds | CPU seconds | Allocated bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| Before | 1.261669 | 1.251876 | 3,713,086,208 | 7,363,610 |
| After | 1.254294 | 1.245930 | 3,689,458,344 | 7,239,316 |

Slice.Base saves 86,423 steps. HLevels wall time rises from 117.294 to
118.245 ms. Data.Nat.Properties uses eight more bytes at the same
step count. The [single round across four modes](modes.csv) agrees on
step totals and preserves 427 family hits and 365 native hits in native
mode. Reference, cached and native wall times rise in this single round.
The small timing differences on the six roots are inconclusive.

On the 60 [Cubical roots](../2026_12_13_lambda_inspection/checked.csv)
plus Sets and FinSet.Base, the initial combined build in reference mode
and the integrated build in native mode both match all 62 definition
counts, 3,247 definitions in total, with three workers.

## Replay

Set `HERE` to this directory's absolute path and `UPSTREAM` to the
Cubical checkout. For the checkpoint comparison use disposable trees
at `a18f6fcb` and `ddd0d3fb`. For completed pairs start both trees at
`7f9d2f98` and apply the first command only to the second tree.
Install the common meters in both, then copy the release binaries
and drivers into the workspace containing the pinned fixtures.

```sh
git diff ddd0d3fb^ ddd0d3fb -- agda-oxide/semantics/core/{eval,unify}.ml | git apply -
git apply --include=agda-oxide/bin/cli.ml --include=measure.ml "$HERE/../2026_12_13_common_evaluation/measure.patch"
git apply "$HERE/../2026_12_14_pending_paths/exit.patch"
git apply "$HERE/drivers.patch"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
ocamlopt -I +unix unix.cmxa assign.ml -o assign
ocamlopt -I +unix unix.cmxa control_modes.ml -o control_modes
```

Run the completed controls before adding any retry observation.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./updated.exe ./suspended.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./updated.exe ./suspended.exe
./control_modes ./suspended.exe "$UPSTREAM" reference
./control_modes ./integrated.exe "$UPSTREAM" native
```

For the two checkpoint builds add [retry.patch](retry.patch), rebuild
and copy the binaries as `before.exe` and `after.exe`. Run the later
cut on both. For the separate family trace add [families.patch](families.patch)
after the retry patch on `492f615b` and use `CUT=guard`. Use the
unobserved binaries without a cut for the resource-limited check.

```sh
git apply "$HERE/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
CUT=assign ./assign "$UPSTREAM" ./before.exe ./after.exe
CUT=later "$AGX" check --jobs 1 --eval-mode reference --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```
