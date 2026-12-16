# Transport displays in Kitcat

The original `src/Core/Transport/Base.lagda.md` in Kitcat at
`c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37` has SHA-256
`2daca0f84641f63749354fd7f8d4c66f483d63e46717c85ed75c880eb26a7c40`.
Agda 2.8.0 accepted the module in a scratch copy of the package.

```sh
agda --no-default-libraries src/Core/Transport/Base.lagda.md
```

Build `agda-oxide/bin/agx.exe` using Dune and pinned OxCaml 5.4.0+ox
on the shared Apple M2 Max. Use the original package options and the
source directory as `ROOT`. Each command includes imports and starts a
fresh process with default limits.

```sh
/usr/bin/time -lp "$EXE" check --jobs 1 --diagnostics compact \
  --eval-mode "$MODE" --include "$ROOT" "$ROOT/Core/Transport/Base.lagda.md"
```

The previous build stopped at line 57 with an undecided
`UselessPragma`. With the display change integrated as c9b6be53,
all four modes checked 28 definitions with byte-identical output.

| Mode | Wall s | User s | Peak RSS bytes | Instructions retired |
| --- | ---: | ---: | ---: | ---: |
| Reference | 0.21 | 0.10 | 29655040 | 859300699 |
| Cached | 0.33 | 0.11 | 29638656 | 860247650 |
| Native | 0.28 | 0.11 | 29573120 | 859448775 |
| Projection | 0.40 | 0.12 | 29638656 | 863264329 |

For equal work, substitute `Core/Kan.lagda.md` in the command above.
Compare the isolated Kan changes before and after adding transport
displays, in reference mode and A, B, B, A order. Both series
returned identical output with 173 definitions.

| Run | Build | Wall s | Peak RSS bytes | Instructions retired |
| --- | --- | ---: | ---: | ---: |
| First | A | 0.78, 0.10 | 29196288, 29147136 | 856646332, 839153991 |
| First | B | 0.13, 0.11 | 29360128, 29327360 | 871387751, 839153022 |
| Repeat | A | 0.09, 0.09 | 29048832, 29048832 | 838322126, 836699900 |
| Repeat | B | 0.08, 0.08 | 29163520, 29163520 | 836528878, 836464029 |

The first pair had a timing outlier and higher instructions for B.
The repeat differed by under 0.2% in mean instructions, with B using
114688 additional peak bytes. These observations don't establish a
speedup.

Five valid displays and seven negative controls matched Agda and all
four modes. The controls include renamed transport, nested helpers,
a repeated argument, invented variables, missing helpers, missing
targets and cycles. The native suite passed 105 pragma cases, 135
elaboration cases and both corresponding differentials.
