# Pattern lambda instances

[Decision 2128](../../../decisions/2128_pattern_lambda_instances.md) · [Addition](additions.txt)

Agda 2.8.0 accepted Agda Core `Checkers/Converter.agda` with an
isolated library file and `--no-default-libraries`. Reference, cached,
native and projection modes checked 84 definitions each with
`check --jobs 1 --diagnostics compact` and includes for Agda Core
`src`, Scope `src` and agda2hs `lib/base`. The standard library's
`System/FilePath/Posix.agda` still checked 10 definitions in reference
mode, exercising equal instance witnesses.

## Equivalent control

Repeat the reference check on `Rules/Typing.agda` with the pinned
development compiler on macOS arm64 under `/usr/bin/time -lp`.
A includes the [split parameter changes](../2026_12_16_split_generalized_parameters/README.md).
B adds pattern lambda deferral and instance search changes.
Output matched byte for byte at 102 definitions. Median wall time
rose from 0.250 to 0.265 s. Median user time stayed at 0.23 s,
median peak RSS fell 0.06% and median instructions fell 0.24%.
The machine was shared with other active builds.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.24 | 0.22 | 38584320 | 1625387032 |
| B | 0.26 | 0.23 | 38731776 | 1615886304 |
| B | 0.27 | 0.23 | 38584320 | 1634785801 |
| A | 0.27 | 0.23 | 38567936 | 1634222000 |
| B | 0.35 | 0.25 | 38567936 | 1616782990 |
| A | 0.25 | 0.23 | 38617088 | 1614450608 |
| A | 0.25 | 0.23 | 38699008 | 1615037263 |
| B | 0.24 | 0.22 | 38551552 | 1613542557 |
