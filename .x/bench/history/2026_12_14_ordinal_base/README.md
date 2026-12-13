# Well-ordered sets in Cubical

[Ordinal.Base](../../../decisions/1181_fibrant_function_motives.md)
adds 76 checked definitions in one new module on Cubical `f92da774`.
The [combined list](checked.txt) contains [773 previous files](../2026_12_14_cubical_group/checked.txt)
and this one, reaching 774 of 1,257 (61.58%).

Run the original source with the package flags and default budgets.

```sh
ag2o check --jobs 1 --diagnostics compact --include "$ROOT" \
  "$ROOT/Cubical/Data/Ordinal/Base.agda"
```

At `1678998d` Ag2O rejected the split at 70:43. With the change, all
four evaluation modes passed using the executable with SHA-256
`7388f40542c68acb4e58bf2f244ea67651897a9de64be6d4078e472cb90f3dba`.
Agda 2.8.0 checked a byte-identical copy with the package flags.
Ag2O still exhausted its budget in separate probes of
`Ordinal.Properties` and `Ordinal`. Neither is included.

## Equal-output control

Run the same command on the imported `Cubical/Relation/Binary/Order/Woset.agda`
using `/usr/bin/time -lp` on Apple Silicon. After one warmup per build,
three alternating pairs gave identical successful output including all
imports. The wrapper itself exports imports and defines no new names.

| Build | Median wall s | Median peak RSS bytes | Median retired instructions |
| --- | ---: | ---: | ---: |
| 1678998d | 0.83 | 152,190,976 | 7,155,355,554 |
| Function motive check | 0.84 | 152,158,208 | 7,158,858,273 |
