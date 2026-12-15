# Open Glue branches at zero and one

[Decision](../../../decisions/1227_glue_opening.md) · [Checkpoints](checkpoints.csv) · [Early pairs](assign.csv) · [Later pairs](later.csv)

Compare release builds of `4551fb3c` with and without the changes to
[Eval](../../../../agda-oxide/semantics/core/eval/eval.ml) and
[Unify](../../../../agda-oxide/semantics/core/unify/unify.ml) in `6bb69ea2`.
Use the pinned OxCaml 5.4.0+ox on Darwin arm64. Concurrent builds and
checks on this machine add timing noise. All modes share these reductions.

## Woset

Use one reference worker on Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`,
`Cubical/Relation/Binary/Order/Woset/Simulation.agda`. Compare the
same [completed retries](../2026_12_14_suspended_record_families/retry.patch).
Each row measures cumulative work before an explicit full collection.
GB are decimal. The assignments solve two metas and one meta respectively.

| Return | Origin / level | Solved / metas | Pending | Before steps | After steps | Before GB | After GB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Guard | 11452 / 11 | 64844 / 69283 | 12 | 73,586,481 | 68,192,998 | 21.832 | 18.299 |
| Assignment | 11452 / 10 | 64846 / 69283 | 32 | 128,964,215 | 117,081,725 | 40.428 | 33.507 |
| Later assignment | 11577 / 9 | 64879 / 69284 | 65 | 333,727,657 | 299,937,566 | 110.951 | 92.055 |

Alternate executable order with fresh processes. In five early pairs
median process CPU time falls from 11.568 to 10.164 seconds (12.1%).
In three later pairs it falls from 32.036 to 27.990 seconds (12.6%).
The updated process uses less CPU in all eight pairs. Step and byte
totals repeat exactly for each assignment and executable.

The heap retained after full collection falls from 110,029,512 to
109,627,656 bytes at the first assignment and from 847,831,608 to
796,116,752 bytes at the later one (6.1%). Peak RSS was not measured.
The observer deliberately stops each run after a return. Without it,
both the updated reference executable and the integrated native executable
still exhaust 650 million steps with status 3. Time to completion remains
unknown.

## What changed

At origin 11452 through the first guard, the
[baseline trace](../2026_12_14_path_line_demand/closing.patch) attributes
12,520,710 of 14,292,374 visits to `quote_part` to the equivalence line.
All 79,244 adjacent pairs of lambdas share a body. Their environments and
first values differ by identity. Each readback visits 158 nodes.
[Separate counters](counts.patch) on the updated evaluator record
transports, direct selections and total visits at that origin. Each
transport missing direct selection reads back the equivalence once.
Exclude these counters from allocation and timing comparisons.

| Evaluator | Minimum steps to save a read | Glue transports | Direct | Readbacks | All visits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Before | 2,048 | 79,245 | 0 | 79,245 | 14,292,374 |
| Rebind | 2,048 | 93,582 | 83,184 | 10,398 | 3,542,800 |
| Rebind | 256 | 78,093 | 69,416 | 8,677 | 3,131,033 |

The reduction makes individual comparisons cheaper. Retaining the old
minimum increases transport count even as visits fall. Together the two
changes save 78.1% of all visits at this guard.

The [exploratory runs](checkpoints.csv) reached the same three returns.
Compare `mark` and `fast_mark` for the production changes. The
`bounded` experiment includes two diagnostic shape samples.

| Variant | Change | Later steps | Allocated GB |
| --- | --- | ---: | ---: |
| mark | Baseline | 333,727,657 | 110.951 |
| bounded | Check freshness by walking both branches | 340,462,148 | 100.349 |
| select | Project the map and proof before closing | 332,893,594 | 107.177 |
| reuse | Require both branch masks to omit the coordinate | 325,119,992 | 102.320 |
| rebind | Rebind the first cell and check the other inputs | 324,161,597 | 102.214 |
| alone | Lower only the minimum to 256 | 321,907,349 | 106.155 |
| fast_mark | Rebind and lower the minimum | 299,937,566 | 92.055 |

The `bounded` trial increases steps. The `select` trial retains
853,535,816 bytes at the later return, an increase of 5,704,208 bytes.
In the [admission sweep](admission.csv) with rebinding, 256 steps
gives the lowest step count at the first assignment among the six
minima tested with unchanged bounds. Dropping to 128 costs 119,414,218
steps. Leave the 4,096-step initial delay and 32 buckets of four entries
unchanged. Keep the full capture test. The sweep includes instrumentation
overhead, so compare its byte totals only within that file.

## Completed inputs

[Seven reference pairs](pairs.csv) follow a warm-up. Alternate the input
and binary orders. Check each exact summary, sum the six inputs in each
round and report medians by column.

| Build | Wall seconds | CPU seconds | Allocated bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| base | 1.371776 | 1.361144 | 3,692,675,736 | 7,129,477 |
| fast | 1.372860 | 1.362229 | 3,691,402,336 | 7,130,009 |

The additional 532 steps (0.0075%) include increases of 571 for Cubes
and 78 for Subtypes. Nat.Properties is unchanged in steps and allocation.
Total allocation drops by 1,273,400 bytes. The small increase in elapsed
time is inconclusive. In a [single four-mode round](modes.csv) all modes
agree on steps within each build. Native mode retains 427 family hits
and 365 native hits.

With three workers, all [60 Cubical inputs](../2026_12_13_lambda_inspection/checked.csv)
plus Categories.Instances.Sets and Data.FinSet.Base match the expected
summaries in the updated reference build and the integrated native build
at `6bb69ea2`, for 62 roots and 3,247 definitions.

## Replay

Use two disposable checkouts of `4551fb3c` and the pinned toolchain.
Set `HERE` to this directory's absolute path, `SUSP` to
`$HERE/../2026_12_14_suspended_record_families`, `PREV` to
`$HERE/../2026_12_14_path_line_demand` and `UPSTREAM` to the pinned
Cubical checkout. Apply the first command only to the second tree.
The CLI meter is split out to match the updated diagnostic context.

```sh
git diff 6bb69ea2^ 6bb69ea2 -- agda-oxide/semantics/core/{eval,unify}.ml | git apply -
git apply --include=measure.ml "$HERE/../2026_12_13_common_evaluation/measure.patch"
git apply "$HERE/cli.patch"
git apply "$HERE/../2026_12_14_pending_paths/exit.patch"
git apply "$SUSP/drivers.patch"
dune build --profile release agda-oxide/bin/agx.exe
ocamlopt -I +unix unix.cmxa measure.ml -o measure
ocamlopt -I +unix unix.cmxa control_modes.ml -o control_modes
ocamlopt -I +unix unix.cmxa assign.ml -o assign
git apply "$PREV/later.patch"
ocamlopt -I +unix unix.cmxa assign.ml -o later
```

Copy the binaries as `base.exe` and `fast.exe`. Use the uninstrumented
workspace binary as `integrated.exe`. Run from the workspace containing
the pinned fixtures and the drivers.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./control_modes ./fast.exe "$UPSTREAM" reference
./control_modes ./integrated.exe "$UPSTREAM" native
```

Add the same retry observer in both trees. Rebuild and copy the binaries
as `mark.exe` and `fast_mark.exe` for the paired runs.

```sh
git apply "$SUSP/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
CUT=assign ./assign "$UPSTREAM" ./mark.exe ./fast_mark.exe
CUT=later ./later "$UPSTREAM" ./mark.exe ./fast_mark.exe
CUT=later "$AGX" check --jobs 1 --eval-mode reference --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use the last command with each marked binary as `AGX` for the three
checkpoint rows. Omit `CUT` and use the binaries without retry observation
for the full input. For the traces add `$PREV/closing.patch` to the
marked baseline or [counts.patch](counts.patch) to the marked updated
tree, rebuild and set `CUT=guard`. Apply only the evaluator change for
the 2,048-step rebind trace.

For the sweep start with the evaluator change only, then add the common
meters, retry observer and [admission.patch](admission.patch). Rebuild
and set `CUT=assign`. The first five columns specify `MINIMUM`, `DELAY`,
`BUCKETS`, `WAYS` and `FILTER`. Filter 0 checks all captures. Filters
1, 2 and 3 try live slots of the outer closure for shallow probes, deeper
comparisons or both respectively. All instrumentation stays in disposable
trees.
