# Record field universe checks

The [paired samples](controls.csv) use the pinned OxCaml 5.4.0+ox on
Apple Silicon macOS and standard-library 2a5a0dec0. Build the native
`agda-oxide/bin/ag2o.exe` from 492f615b (base1196) and with the
[record change](../../../decisions/1196_record_field_universes.md)
(fix1196). Run each in a fresh process with
`/usr/bin/time -lp ag2o check --diagnostics compact --include SRC SRC/MODULE.agda`
where SRC is the standard-library source root. Alternate the revision
order five times. Compare successful stdout byte for byte in each pair.

| Module | Definitions | Median wall s before / after | Median user s before / after | Median peak RSS bytes before / after |
| --- | ---: | ---: | ---: | ---: |
| Effect/Foldable | 43 | 0.51 / 0.51 | 0.47 / 0.47 | 115,474,432 / 115,490,816 |
| Relation/Binary/Bundles | 583 | 0.05 / 0.05 | 0.04 / 0.04 | 25,362,432 / 25,378,816 |

The first module uses Setω records. The second exercises finite
universe checks. Both retain the same output and median wall time at
this resolution. Each median peak RSS rose by 16,384 bytes.

Two unchanged package modules now complete more work. The previous
checker rejected both at their record declarations. A single run
including imports gave the following results with source roots
`agdarsec/src`, `standard_library_classes` and `standard_library/src`.
The changed outcomes preclude a speed comparison.

| Module | Revision | Before | After | Wall s before / after |
| --- | --- | --- | --- | ---: |
| Level.Bounded | 28c5233 | rejected at line 37 | 51 definitions | 0.14 / 0.19 |
| Class.Setoid.Core | a21d7b5 | rejected at line 7 | 207 definitions | 4.47 / 4.55 |
