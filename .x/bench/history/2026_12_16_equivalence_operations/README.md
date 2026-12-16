# Equivalence operations in Kitcat

The original `src/Core/Equiv/Base.lagda.md` in Kitcat at
`c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37` has SHA-256
`ce7cd2de8df401c66bfaf493622c00167a3b63ae4b59a31cbb8360dfceb04c96`.
Agda 2.8.0 accepted the module in a scratch copy of the package.

```sh
agda --no-default-libraries src/Core/Equiv/Base.lagda.md
```

Build `agda-oxide/bin/agx.exe` using Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Use the original package options and the
source directory as `ROOT`. Each command includes imports and starts a
fresh process with default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Core/Equiv/Base.lagda.md"
```

Before this change the module stopped at line 33. All four modes of
the isolated patch on bb8123d5 checked 75 definitions with identical
output.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.73 | 0.10 | 30228480 | 957323825 |
| Cached | 0.10 | 0.09 | 30179328 | 936480538 |
| Native | 0.10 | 0.09 | 30228480 | 936711359 |
| Projection | 0.10 | 0.09 | 30326784 | 939924422 |

For equal work, use `Core/HCompU.lagda.md` in reference mode.
This includes the shared transport witness check. Compare bb8123d5
with the patch in A, B, B, A order. Each run checked six definitions
with byte-identical output.

| Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: |
| A | 0.20, 0.18 | 36323328, 36339712 | 1282713763, 1279968891 |
| B | 0.17, 0.16 | 36388864, 36257792 | 1280694285, 1279779535 |

Mean instructions differed by under 0.1%. Peak RSS was up to
49152 bytes higher in B. The first reference process on the full
module was a wall-time outlier. No timing claim follows.

Three accepted and twelve rejected controls matched Agda 2.8.0
with `--no-libraries --double-check` and all four modes. Controls
cover a projection and a defined forward map, an unrelated domain,
a reversed function carrier, the wrong field, changed path endpoints,
module parameters and duplicate imports in both orders. The lint
target, 109 pragma cases, 135 elaboration cases and both
differentials passed.

The next dependency of `Core/Trait/Num`, `Core/HLevel/Base`, fails
Agda 2.8.0 termination checking at lines 140–163 with the original
library flags. Ag2O also reports the call from `inner` at line 163.
This result does not count as a checked module.
