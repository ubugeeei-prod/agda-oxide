# Grouped heads in Kitcat records

Compare `36c05e44` with the [grouped head check](../../../decisions/2172_grouped_record_heads.md).
Build `agda-oxide/bin/ag2o.exe` with four Dune jobs on macOS arm64,
Apple M2 Max, OxCaml 5.4.0+ox.

## Original module

Use [Kitcat at c8711ce5d28b](https://github.com/biocini/kitcat/tree/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37)
and its own `kitcat.agda-lib`. From the package directory set
`FILE` to `src/Bb/CatsWithExplicitInterchange/Gist/CodepExtractAgree.lagda.md`.
Agda 2.8.0 accepted this original source. The reference baseline
rejected the signature at 134.3 before the final record field.

```
agda --no-default-libraries FILE +RTS -M3400M -RTS
ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include src FILE
```

All four modes checked 240 definitions and printed byte-identical
output. Use fresh processes and `/usr/bin/time -lp` throughout.

| Mode | Wall seconds | User seconds | Peak RSS in bytes |
| --- | ---: | ---: | ---: |
| reference | 0.11 | 0.11 | 31539200 |
| cached | 0.11 | 0.11 | 31555584 |
| native | 0.11 | 0.11 | 31784960 |
| projection | 0.12 | 0.11 | 31637504 |

The record and head record tests passed 50 named cases including
the eta differential. Agda 2.8.0 with
`--double-check --ignore-interfaces --no-libraries` and all four
evaluators agreed on 17 controls. Infix operands, wildcards, a
named trailing argument, an operator used as a prefix and an
ordinary prefix passed. Twelve negative cases included an unrelated
operator, constructor and synonym patterns, incorrect visibility,
a repeated binder, a wrong label and a wrong result.

## Equivalent results

Repeat the reference command on successful inputs in baseline,
candidate, candidate, baseline order. Output matched byte for byte
on each row.

| Input under src | Wall seconds | User seconds | Peak RSS in bytes | Retired instructions |
| --- | --- | --- | --- | --- |
| `Core/Trait/Quiver.lagda.md` | 0.01 0.02 0.02 0.01 | 0.01 0.01 0.01 0.01 | 21102592 21069824 21069824 21102592 | 123933120 123665226 123465186 123177419 |
| `Bb/OneTwist/Base.lagda.md` | 0.09 0.13 0.09 0.10 | 0.09 0.11 0.09 0.09 | 29523968 29425664 29376512 29507584 | 867486974 868392696 867329767 867629351 |

Mean instructions rose by 0.008% and 0.035%. Mean peak RSS fell
slightly on both inputs. Wall time rose in these short runs.
