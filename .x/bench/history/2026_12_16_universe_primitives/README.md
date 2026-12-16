# Universe primitives in Kitcat

The original `src/Core/HCompU.lagda.md` in Kitcat at
`c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37` has SHA-256
`86ecb60c3c7c244f41afdfccc5e9ee96ba634f2ba1b5d6fa1bf7345e40b13d64`.
Agda 2.8.0 accepted the module in a scratch copy of the package.

```sh
agda --no-default-libraries src/Core/HCompU.lagda.md
```

Build `agda-oxide/bin/agx.exe` using Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Use the original package options and the
source directory as `ROOT`. Each command includes imports and starts a
fresh process with default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Core/HCompU.lagda.md"
```

The old checker refused the first primitive at line 19. Checking
the primitives exposed the transport witness at line 46. With both
changes integrated as 27abd783 all modes checked six definitions with
identical output.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.74 | 0.12 | 36143104 | 1299200146 |
| Cached | 0.13 | 0.13 | 36241408 | 1279421396 |
| Native | 0.13 | 0.13 | 36208640 | 1279404152 |
| Projection | 0.13 | 0.12 | 36044800 | 1284327102 |

For matched work use `Core/Transport/Base.lagda.md` in reference
mode on the isolated series immediately before and after the change.
The four runs in A, B, B, A order returned identical output for 28
definitions. They include the newly published subtype projection.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.09, 0.09 | 29622272, 29491200 | 858981329, 856560620 |
| B | 0.09, 0.09 | 29425664, 29376512 | 856940273, 856580665 |

Mean instructions differed by under 0.2%. The reference process on
the full module had a wall-time outlier. No timing claim follows.

Two valid and thirteen invalid reduced modules agreed across all
modes and Agda 2.8.0 with `--no-libraries --double-check`.
Controls covered visibility, erasure, endpoints, wrong base and
result types, a malformed fiber, a changed target point and duplicate
bindings in either import order. The native suite passed 107 pragma
cases, 135 elaboration cases and both corresponding differentials.
