# Demand for individual fields in quoted Glue systems

[Decision](../../../decisions/1254_face_slots.md)

Use Darwin arm64, OxCaml 5.4.0+ox, release builds at `ff85822a`
and Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`. Vary only
`unify.ml` between builds. Check
`Cubical/Relation/Binary/Order/Woset/Simulation.agda` with one worker
in reference mode.

## Which slots matter?

On the baseline at origin 11452 with 64,894 solved metas, 1,311,050
standalone lambda restrictions visit 27,539,502 environment cells.
The ordinary 64-node analysis reports an unknown mask for every
whole body. The inclusive substitution cost of the visits is
72,196,596 steps. Outside this phase the corresponding counts are
696,745 calls, 14,187,278 cells and 14,188,878 steps.

[Sample](slots.csv) every 1,024th eligible standalone closure with
a 4,096-node walk. All 1,280 late samples mention four slots each,
5,120 out of 26,931. All mention the assigned variable. It is in
slot zero in 1,270 samples. None mention any of the 304 compound
captures. The sample measures syntactic references. The implementation
checks independence for each selected field on every use.

## Compare work at the same returns

The [earlier markers](../2026_12_14_projected_faces/README.md)
identify a guard, an early assignment and a later assignment. Also
count consecutive returns at origin 11452 with zero equations
pending on entry and the same 64,894 solved metas on entry and
return. The [first eight](retries.csv) agree in level, solved and
total meta counts in both builds. This measures solver progress
without asserting equality of individual solutions.

| Variant | Steps through return 8 | Allocated GB |
| --- | ---: | ---: |
| Baseline | 555,847,382 | 178.682 |
| Compare matching syntax and captures | 555,847,382 | 178.682 |
| Select a field after ordinary restriction | 553,990,971 | 175.210 |
| Extend the whole-body mask walk | 494,823,675 | 181.668 |
| Select first, charge only selection | 502,428,284 | 177.812 |
| Select first, also charge cells | 523,083,951 | 173.982 |

The [checkpoints](checkpoints.csv) include a separate experiment on
the previously optimized representation with a captured union. A
16-entry list of applied images hit 290,888 times in 453,564 probes.
At the later assignment this reached 177,254,170 steps and 57.744 GB,
compared with 176,981,632 steps and 57.656 GB for field selection.
The list adds retained state and the experiment stopped there.

The extended 512-node walk for the entire body reduced reported
steps while increasing allocation by 2.99 GB. Both that experiment
and the variant charging only selection ignored the number of cells
inspected. The 192-step threshold for sharing completed lambda
inspections makes later reuse sensitive to this cost. The selected
variant charges each inspected cell and retains the ordinary
64-node syntax bound.

Across [three pairs](eighth.csv), alternating which executable runs
first, median process CPU to return eight falls from 55.397313 to
54.100697 seconds (2.34%). All three pairs improve. Steps fall 5.89%
and cumulative allocation falls 2.63%, saving 4,699,460,112 bytes.
Live bytes after a major collection increase by eight to 774,759,544.
Time starts with the process and ends at the marker. The driver
requires the marker and a deliberate exit with status 3.

## Controls

In [seven alternating rounds](pairs.csv) after warmup, the six
completed roots in reference mode have identical totals in both
builds at 7,041,926 steps and 3,694,967,512 allocated bytes. Median
summed wall time falls from 1.529838 to 1.527545 seconds. Median
summed CPU rises from 1.467382 to 1.475298 seconds (0.54%). The
largest increases in per-root median CPU are Cubes (11.6 ms) and
Slice/Base (9.5 ms). A [single pass in each mode](modes.csv)
preserves the expected output, steps, allocations and hit counts
within each mode, including 427 family hits and 365 native hits in
native mode.

In the 62-root check with three workers, the isolated reference
build and the integrated native build at `639bb0ec` produce
byte-identical output for 3,247 definitions. The unmarked Woset
runs still exit with status 3 at the 650 million step budget.
None of the timings above measures a completed Woset check.

## Integration check

The [parent and integrated builds](integrated.csv) include four more
metas at the late returns. All eight levels and counts agree within
the new pair. Between `6978d19f` and `639bb0ec`, steps through
return eight fall from 556,411,192 to 523,645,107 and allocation
falls from 179,176,529,176 to 174,472,245,520 bytes. Both retain
774,761,416 live bytes. Only use work and allocation from these
runs since other verification tasks ran concurrently.

## Reproduction

Set `HERE` to this directory's absolute path, `SUSP` to
`$HERE/../2026_12_14_suspended_record_families` and `UPSTREAM` to
the pinned Cubical tree. Use the same spelling of each input path
in both builds. Start with two disposable checkouts of `ff85822a`.
Apply the first command only in the second tree. The diff isolates
the field rule from concurrent elaboration and evaluator changes.

```sh
git diff 639bb0ec^ 639bb0ec -- agda-oxide/semantics/core/unify.ml | git apply -
git apply --include=measure.ml "$HERE/../2026_12_13_common_evaluation/measure.patch"
git apply "$HERE/../2026_12_14_glue_opening/cli.patch"
git apply "$HERE/../2026_12_14_pending_paths/exit.patch"
git apply "$SUSP/drivers.patch"
git apply "$HERE/../2026_12_14_path_line_demand/later.patch"
ocamlopt -I +unix unix.cmxa measure.ml -o measure
ocamlopt -I +unix unix.cmxa control_modes.ml -o control_modes
dune build --profile release agda-oxide/bin/agx.exe
```

Save the two binaries as `base.exe` and `fast.exe`. Run the drivers
from a workspace with the pinned fixtures. Set `NATIVE` to the
integrated native test build from `./x check --full --no-cache`.
Run the last command on the unmarked binaries, with `AGX` and
`MODE` corresponding to each of the two root checks.

```sh
./measure 7 reference cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./measure 0 reference,cached,projection,native cubes,sub,slice,iso,levels,nat ./base.exe ./fast.exe
./control_modes ./fast.exe "$UPSTREAM" reference
./control_modes "$NATIVE" "$UPSTREAM" native
"$AGX" check --jobs 1 --eval-mode "$MODE" --max-steps 650000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Apply the observers in each tree. Save the resulting binaries as
`witness.exe` and `fast_mark.exe` for the paired run. For a single
trace use the last command above with `MODE=reference` and
`CUT=eighth` in the environment. Subtract reported remaining fuel
from 650,000,000 for cumulative steps.

```sh
git apply "$SUSP/retry.patch"
git apply "$HERE/eighth.patch"
git apply "$HERE/driver.patch"
ocamlopt -I +unix unix.cmxa assign.ml -o eighth
dune build --profile release agda-oxide/bin/agx.exe
CUT=eighth ./eighth "$UPSTREAM" ./witness.exe ./fast_mark.exe
```

For the individual trials apply exactly one of `same.patch`,
`component.patch`, `general.patch`, `uncharged.patch` or
`images.patch` to the marked baseline and rebuild. Use `CUT=later`
for images. For the slot census apply `slots.patch` after
`retry.patch` alone and run to the budget without `CUT`. Inspect
`SLOTS` groups 0 and 4. Each `SHAPE` line gives the group, assigned
level, ordinary and extended masks, body preview and captures. Read
the extended mask from the low bit in list order. Count captures
other than bare `v` or `d` heads with empty spines (`/0`) as compound.

For the integration check repeat the individual marked runs from
`6978d19f` and `639bb0ec` with their own sources. Change only the
solved count in `eighth.patch` from 64894 to 64898. Inspect the
`RETRY` and `MARK` lines directly. The paired timing driver checks
the earlier counts.
