# Projected relations and interval endpoints

[Decision](../../../decisions/1240_projected_relations.md) · [Inspections](comparisons.csv) · [Variants](checkpoints.csv) · [Pairs](later.csv)

Use release builds on Darwin arm64 with the pinned OxCaml 5.4.0+ox.
Start at `e3a00ca4`. Change only
[unify.ml](../../../../agda-oxide/semantics/core/unify/unify.ml) through
`a60c3db5`, keeping even the other changes on main outside the pair.
The later integration check uses the complete repository.

## Locate the repetition

Check `Cubical/Relation/Binary/Order/Woset/Simulation.agda` at
Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f` with one worker in
reference mode. At the [first guard](../2026_12_14_glue_opening/README.md)
take cumulative [counts](counts.patch) of successful inspections under
the opening guard. Group forced pairs by head and elimination count.
The table keeps matching labels with over 20,000 occurrences. Labels
use `v` for a rigid level, `d` for a definition, `b` for a blocked call
and `c` for a constructor. The costs include descendants and overlap.

* The pair of four-elimination rigid variables at level two occurs
  2,218,073 times. Only 514 comparisons take at least 64 steps.
* The four-argument `Σ` (29) occurs 2,198,859 times. In `less`, the
  relation comparison pairs a direct projection with another
  direct projection or with the local `_≺_` helper. Its clause applies
  the relation field to `str` of a captured variable. The body of
  `str` supplies the parameters of the second projection. The caller
  supplies its receiver. These trees explain the extra work per alias.
* Another 781,410 equal `i0` pairs (7) spend three steps each, including
  two visits to interval normalization.
* For comparisons costing at least 64 steps, record the last pair with
  the same binder level and two bounded hashes in the same inspection.
  Count repeats at the same or shallower depth and check both identities.
  Of 89,620 large `cong` pairs (100), 37,467 repeat a hash pair but
  none repeat both identities in that slot. Hashes do not certify equality.

The [call table trial](calls.patch) admits successful same-head
definition comparisons of at least five eliminations and 256 steps.
Look in four slots, checking the exact ordered graphs with 128 steps
per side. Even with backoff, steps to the first guard rise from
59,959,616 to 69,587,496 and allocation rises by 739 MB. Stop there.
The diagnostic and table are absent from the selected build.

## Compare completed retry returns

The [direct trial](direct.patch) recognizes two explicit projections.
The [alias trial](aliases.patch) also follows the lifted helper. These
two early versions permit a shared final argument by identity.
The combined implementation requires bare rigid captures on both
sides, including the final argument. The endpoint change alone uses
`6b5cd9f8`. All numbers below are cumulative, including setup.

| Build | Guard steps | Early steps | Later steps | Later allocated GB |
| --- | ---: | ---: | ---: | ---: |
| Base | 59,959,616 | 105,002,778 | 274,928,498 | 88.754 |
| Direct | 58,772,299 | 102,640,781 | 268,327,073 | 84.674 |
| Aliases | 52,749,013 | 90,626,044 | 233,320,431 | 71.008 |
| Endpoints | 58,399,038 | 101,889,218 | 265,913,974 | 87.531 |
| Combined | 51,184,514 | 87,509,669 | 224,310,758 | 69.787 |

At origin 11452 and level 11 the pending count changes from 11 to
12 with 64,844 of 69,283 metas solved. At the same origin and level
10 the retry solves two metas, leaving 32 pending equations. At
origin 11577 and level 9 it solves one, reaching 64,879 of 69,284
with 65 pending. The selected build and baseline agree on all three
returns. The observer checks solver counters. It does not inspect
individual solutions.

In [three alternating pairs](later.csv) the median CPU time to the last
return drops from 26.155 to 22.292 seconds (14.8%). Steps fall by 18.4%
and allocated bytes by 21.4%. The live heap after a full collection
stays at 762.16 MB (56 bytes less). The collection comes after the
timing observation. Peak RSS is unknown.

## Completed inputs

Use [seven rounds](pairs.csv) after a warm-up. Alternate executable
and input order. Require the exact checked path and definition count.
Sum six files in each round, then take medians.

| Build | Wall seconds | CPU seconds | Allocated bytes | Steps |
| --- | ---: | ---: | ---: | ---: |
| Base | 1.264132 | 1.255210 | 3,690,829,080 | 7,076,511 |
| Combined | 1.265541 | 1.256534 | 3,686,130,864 | 7,041,559 |

All five Cubical inputs use fewer steps and allocate less.
Data.Nat.Properties stays flat on both measures. Median wall time
rises 1.409 ms overall, including increases of 6.984 ms on Cubes and
3.007 ms on Subtypes when considered individually. There is no
demonstrated speedup for these completed checks. The [mode run](modes.csv)
has identical steps across reference, cached, projection and native
within a build. Both native runs retain 427 family hits and 365 native
hits. Cached mode takes 6.572 ms longer in this single trial.

## Integration

On `a60c3db5`, [repeat the three observations](integration.csv)
with the repository's current checker and again with only `unify.ml`
from `e3a00ca4`. Both runs reproduce the corresponding step and solver
counts. They overlap other checks and are excluded from the timing
comparison.

With no retry observer, the [60 upstream roots](../2026_12_13_lambda_inspection/checked.csv)
plus Categories.Instances.Sets and Data.FinSet.Base match every expected
summary in both the isolated reference build and the integrated native
build. The three-worker runs produce identical output for 62 roots and
3,247 definitions.

The observer deliberately stops with status 3. Separately the full
Woset file still consumes the entire 650 million steps in both
reference and native mode without the observer. The measurements
cannot establish a time to completion.

## Remaining work

The [sampling patch](../2026_12_14_constant_paths/sample.patch) records
a stack on single ticks with a multiple of 131,072 steps left. Bulk
charges can skip points. Of [1,711 samples](samples.csv) through the
later return in the combined build, 585 are in conversion, 307 in case
bodies and 173 in variable bounds. Among the [next frames](callers.csv)
of the conversion samples, 420 are argument comparisons. The case
body samples split between ordinary definition application (159)
and the argument collector (148). These counts reflect steps. They
cannot attribute CPU time. It remains open which argument values need
to be constructed more than once.

## Reproduction

Set `HERE` to this directory's absolute path, `SUSP` to
`$HERE/../2026_12_14_suspended_record_families` and `UPSTREAM` to the
pinned Cubical tree. Prepare two disposable trees at `e3a00ca4`. Use
the first line only in the second tree. For the endpoint-only run
substitute `6b5cd9f8` for `a60c3db5`. Keep the same path spelling
throughout each pair.

```sh
git diff e3a00ca4 a60c3db5 -- agda-oxide/semantics/core/unify.ml | git apply -
git apply --include=measure.ml "$HERE/../2026_12_13_common_evaluation/measure.patch"
git apply "$HERE/../2026_12_14_glue_opening/cli.patch"
git apply "$HERE/../2026_12_14_pending_paths/exit.patch"
git apply "$SUSP/drivers.patch"
git apply "$HERE/../2026_12_14_path_line_demand/later.patch"
ocamlopt -I +unix unix.cmxa measure.ml -o measure
ocamlopt -I +unix unix.cmxa control_modes.ml -o control_modes
ocamlopt -I +unix unix.cmxa assign.ml -o later
dune build --profile release agda-oxide/bin/agx.exe
```

Copy the two resulting binaries to `base.exe` and `fast.exe`. Use a
workspace containing the drivers and pinned fixtures for these checks.
Use the integrated native executable for the second 62-root run.
For full Woset checks run the last command below on the unmarked
binaries with no `CUT`, selecting the corresponding evaluator.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./control_modes ./fast.exe "$UPSTREAM" reference
```

Apply the [observer](../2026_12_14_suspended_record_families/retry.patch)
in each tree and rebuild. Save both binaries as `mark.exe` and
`fast_mark.exe`. The driver requires status 3 at the specified return.
For the individual observations set `AGX` to the marked executable.

```sh
git apply "$SUSP/retry.patch"
dune build --profile release agda-oxide/bin/agx.exe
CUT=later ./later "$UPSTREAM" ./mark.exe ./fast_mark.exe
CUT=later "$AGX" check --jobs 1 --eval-mode reference --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For individual baseline experiments apply exactly one of `counts.patch`,
`calls.patch`, `direct.patch` or `aliases.patch` after the observer.
Rebuild and use the last command with `CUT=guard` for counts and calls,
`CUT=later` for direct and aliases. For the sample run apply
`$HERE/../2026_12_14_constant_paths/sample.patch` to the marked
combined build. Count the first frame after `Term.tick` and, for the
two largest categories, the immediately following frame.
