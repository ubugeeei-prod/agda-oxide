# Group structure on an Eilenberg–Mac Lane space

The [cumulative list](checked.txt) contains the
[previous 772 modules](../2026_12_14_local_path_types/checked.txt) and
`Cubical/Homotopy/EilenbergMacLane/GroupStructure.agda`.
All 78 definitions in this file passed on the original Cubical revision
`f92da774` under default limits. The total is 773 of 1,257 (61.50%).

Run the following with ROOT set to the package directory.

```sh
ag2o check --jobs 1 --diagnostics compact --include "$ROOT" \
  "$ROOT/Cubical/Homotopy/EilenbergMacLane/GroupStructure.agda"
```

The integrated reference executable with SHA-256
`152aef8e98da06e4f3abf18e5b945699c6137aa5df1072dc9a31e599d748277b`
took 43.59 s elapsed, 36.39 s user and 2,260,074,496 bytes of peak RSS
on Apple Silicon during concurrent checks. A separate copy with
byte-identical input passed ordinary Agda 2.8.0 checking with the
package flags and cached imports. The optional upstream `--double-check`
failed in the imported `Cubical/Foundations/Prelude.agda` at 588:39
with `ShouldBePath` before reaching the new module.
