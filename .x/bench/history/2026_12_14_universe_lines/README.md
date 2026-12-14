# Closing universe lines in smash products

[Decision 1380](../../../decisions/1380_universe_lines.md) changes line
closure in universe composition. On an Apple M2 Max with the workspace
OxCaml compiler, compare the executable at `03e0f623` with this change.
Use the unmodified Cubical checkout at `f92da774` with its library flags.

```sh
/usr/bin/time -lp ag2o check --jobs 1 --eval-mode reference \
  --diagnostics compact --include "$ROOT" "$ROOT/Cubical/HITs/SmashProduct/Base.agda"
```

| Build | Definitions | Retired instructions | User seconds | Max RSS in bytes |
| --- | ---: | ---: | ---: | ---: |
| Before | 197 | 89,322,133,854 | 8.85 | 685,326,336 |
| After | 197 | 88,576,030,974 | 8.77 | 671,825,920 |

The two outputs matched byte for byte. Each row is one run alongside
other checks. Timing is illustrative.

For `Hexagon.agda`, the earlier run was stopped externally for memory
growth. There is no equal-work speed ratio for that file. After the
change, the reference evaluator checked all 33 definitions in 22.60 s
wall time. Native evaluation took 22.51 s wall time, retired
231,057,523,759 instructions and used 1,818,263,552 bytes maximum RSS.
Agda 2.8.0 accepted the original file with the library flags.
