# Indexed transport between types

[Decision 1355](../../../decisions/1355_indexed_type_transport.md)

The [feature suite](../../../fixtures/owned/features/README.md) now agrees
with Agda 2.8.0 on 993 of 1,072 cases. Both formerly rejected positive
Cubical cases check. The two negative cases that imported them now
reach and fail on their own declarations. The reference, cached, native
and projection evaluators also agree with Agda on the explicit index
correction, the Boolean swap and its negative control, and the cases
with erased and relevant motives.

## Equal-output control

Compare the development build at `8ca31fa3` with the changed build on
Apple Silicon macOS with OxCaml 5.4.0+ox. Run in the repository root.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact \
  --include .x/fixtures/git/cubical \
  agda-oxide/semantics/core/eval.agda \
  .x/fixtures/git/cubical/Cubical/Core/Glue.agda \
  .x/fixtures/git/cubical/Cubical/Core/Primitives.agda
```

All [16 measured pairs](samples.csv) produced identical stdout with
1,183, 21 and 11 checked definitions. One warmup pair was discarded.

| Build | Median wall seconds | Median peak RSS bytes | Median retired instructions |
| --- | ---: | ---: | ---: |
| Baseline | 0.160 | 40,304,640 | 1,337,405,719.5 |
| Changed | 0.165 | 40,222,720 | 1,338,350,299 |

The median retired instruction count rose by 0.07%. Wall times overlapped
while native checks were running.
