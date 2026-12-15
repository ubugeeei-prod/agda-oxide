# Open captured paths and project Glue images on demand

[Decision](../../../decisions/1214_path_line_demand.md) · [Checkpoints](checkpoints.csv) · [Five early pairs](assign.csv) · [Three later pairs](later.csv)

Compare release builds of `306c4050` and the same tree with the
[evaluator](../../../../agda-oxide/semantics/core/eval/eval.ml) change from
`78875400`. Use the pinned OxCaml 5.4.0+ox on Darwin arm64. Other builds
and checks shared this machine. Use steps and allocated bytes to identify
changes in work. Timing differences include system noise.

## Woset

Use one worker in reference mode on Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`,
`Cubical/Relation/Binary/Order/Woset/Simulation.agda`. The same
[retry observer](../2026_12_14_suspended_record_families/retry.patch)
marks completed equations in both builds. The table compares cumulative
work through each return, before full collection. GB are decimal.

| Return | Origin | Solved / metas | Pending | Before steps | After steps | Before GB | After GB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Guard | 11452 | 64844 / 69283 | 12 | 84,236,593 | 73,584,852 | 24.867 | 21.831 |
| Assignment | 11452 | 64846 / 69283 | 32 | 149,969,051 | 128,962,586 | 46.478 | 40.428 |
| Later assignment | 11577 | 64879 / 69284 | 65 | 390,570,853 | 333,726,028 | 127.508 | 110.950 |

The level-10 assignment solves two metas. Five pairs of fresh processes
alternate binary order. Median process CPU time falls from 16.395 to
15.177 seconds (7.4%). At the later level-9 assignment the single
checkpoint runs took 35.588 and 38.551 seconds. The latter overlapped
a build. In three additional alternating pairs, the median falls from
35.649 to 31.983 seconds (10.3%). The changed binary used less CPU
time in all three pairs. The step and allocation totals at each
assignment agree across repeats for each binary.

Live bytes after full collection stay at 110,028,472 and 847,830,568
at the respective assignments. Lower cumulative allocation does not
imply a smaller retained heap. These observations do not measure peak RSS.

Without the retry observer the full input still exhausts 650 million
steps with status 3, both in the reference comparison build and in
native mode on the integrated `78875400` build. The observer deliberately
ends a run at a return. It establishes neither completion of the whole
input nor a time to completion.

## Attribution

At the first guard the [opening trace](openings.patch) groups the work
of finding a fresh point and applying a family by the heads of the
wrapper and its capture. Two groups of `PathP.apply` wrappers yielding
Σ account for 79,836 and 80,838 openings. Their bound searches cost
3,462,969 and 3,177,404 steps. Application costs another 319,344 and
80,838 steps. The implementation checks the registered eliminator and
the captured lambda, with no dependency on a particular library name.

[Exploratory builds](checkpoints.csv) use the same observer. Compare
`base_mark` and `line_mark` for the shipped difference. The other rows
isolate variants tried during development.

| Variant | Change | Steps through later assignment | Allocated GB |
| --- | --- | ---: | ---: |
| interior | Open a captured path lambda directly | 357,773,348 | 126.539 |
| project | Also skip projection parameters while opening a record line | 361,041,908 | 126.474 |
| share | Instead use the recent quotation table in line abstraction | 357,773,348 | 126.700 |
| direct | Add the checked Glue image rule to interior | 333,726,028 | 110.932 |
| pairsys | From interior, select endpoint pairs in the shared partial union | 343,930,381 | 115.174 |
| combo | From direct, select the equivalence branch before closing | 339,789,480 | 111.589 |

The shared pair and branch variants require extra structural checks and
save less work than projecting the map alone. The shipped version factors
out the projection entry with the ordinary resumed call. It adds 18.3 MB
through the later return relative to `direct` at identical step counts.

## Remaining readback

On the updated build the [closing observer](closing.patch) counts
`quote_part` visits at origin 11452 through the first guard. Attribute
each visit to the innermost active Glue line. The step deltas include
work nested inside a line. The observer reproduces the same 73,584,852
steps and guard counters. Exclude its allocations from the comparison.

| Line | Closings | Visits | Inclusive steps |
| --- | ---: | ---: | ---: |
| Base level | 79,245 | 79,245 | 0 |
| Base type | 79,245 | 633,960 | 316,980 |
| Equivalence | 79,245 | 12,520,710 | 4,358,475 |
| Partial level and type | 0 | 0 | 0 |
| Outside those lines | | 1,058,459 | |

Equivalence readback accounts for 87.6% of these node visits.
Each closing visits exactly 158 nodes and consumes 55 steps.
All 79,244 consecutive pairs of
equivalence lambdas share a physical body. None share the lambda value,
the environment list or even its first entry by identity. The observer
retains one previous value for this test only. This suggests testing a
shared traversal of the body with the current captures. It gives no
evidence for reusing the previous result.

## Completed checks

[Seven reference pairs](pairs.csv) follow a warm-up. Alternate binary
and input order, require the exact path and definition count for each
of six pinned inputs, then take the median of six-root totals by round.
These binaries include only the same CLI meters.

| Build | Wall seconds | CPU seconds | Allocated bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| base | 1.955209 | 1.916915 | 3,691,484,040 | 7,238,986 |
| fast | 1.920127 | 1.884576 | 3,692,063,280 | 7,126,120 |

Slice.Base saves 62,674 steps and Cubes saves 28,259. Nat.Properties
is unchanged in steps and allocation. Allocation rises by 579,240 bytes
in aggregate, including increases of 959,216 bytes in Cubes and
1,009,072 bytes in Subtypes. Median Subtypes wall time rises from
240.697 to 242.708 ms. In the [single four-mode round](modes.csv)
projection wall time rises from 1.934 to 2.018 seconds. The small timing
differences are inconclusive. All four modes agree on step totals.
Native mode retains 427 family hits and 365 native hits.

The [60 upstream inputs](../2026_12_13_lambda_inspection/checked.csv)
plus Sets and FinSet.Base all match the expected summaries with three
workers, 62 roots and 3,247 definitions. Use the reference comparison
build and the integrated native build for these two checks.

## Replay

Set `HERE` to this directory's absolute path, `PREV` to
`$HERE/../2026_12_14_suspended_record_families` and `UPSTREAM` to
the pinned Cubical checkout. Follow the [previous driver setup](../2026_12_14_suspended_record_families/README.md#replay)
in two disposable trees at `306c4050`. Replace the previous runtime
diff with the first command below in the second tree only. Use
`measure.patch`, `exit.patch` and `drivers.patch` unchanged. Copy the
release binaries as `base.exe` and `fast.exe`. Run the controls in a
workspace containing the fixtures.

```sh
git diff 78875400^ 78875400 -- agda-oxide/semantics/core/eval.ml | git apply -
./measure 7 reference cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./control_modes ./fast.exe "$UPSTREAM" reference
./control_modes ./integrated.exe "$UPSTREAM" native
```

For checkpoints add the same retry patch in both trees, rebuild and copy
the results as `base_mark.exe` and `line_mark.exe`. Compile the later
driver from a copy of the first driver using [later.patch](later.patch).
For the separate traces add [openings.patch](openings.patch) to the
marked baseline or [closing.patch](closing.patch) to the marked updated
tree. Rebuild each trace binary and use `CUT=guard`. Use `CUT=later` with
each marked binary for the three checkpoint rows. Omit `CUT` and use the
unmarked binaries for the full input.

```sh
git apply "$PREV/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
git apply "$HERE/later.patch"
ocamlopt -I +unix unix.cmxa assign.ml -o later
CUT=assign ./assign "$UPSTREAM" ./base_mark.exe ./line_mark.exe
CUT=later ./later "$UPSTREAM" ./base_mark.exe ./line_mark.exe
CUT=guard "$AGX" check --jobs 1 --eval-mode reference --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```
