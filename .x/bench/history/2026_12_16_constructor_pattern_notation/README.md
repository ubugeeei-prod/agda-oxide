# Constructor pattern notation

[Decision 2118](../../../decisions/2118_constructor_pattern_notation.md) · [Additions](additions.txt)

Agda 2.8.0 accepted both Agda Core roots with an isolated library file
and `--no-default-libraries`. In reference, cached, native and projection
modes, `Reduce.agda` checked 59 definitions and `Rules/Conversion.agda`
checked 53. Use `check --jobs 1 --diagnostics compact` with includes for
Agda Core `src`, Scope `src` and agda2hs `lib/base`.

## Equivalent control

Repeat the same check in reference mode on `Syntax/Substitute.agda`
with the pinned development compiler on macOS arm64 and
`/usr/bin/time -lp`. A includes the [erasure and instance changes](../2026_12_16_erased_constructor_parameters/README.md).
B adds the constructor pattern change. Output matched byte for byte
at 57 definitions. Median elapsed time moved from 0.175 to 0.17 s,
user time stayed at 0.16 s, median peak RSS was the same and median
instructions fell 0.02%. No speedup is inferred.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.17 | 0.16 | 35160064 | 1301466861 |
| B | 0.17 | 0.16 | 35192832 | 1300803460 |
| B | 0.17 | 0.16 | 35225600 | 1301806248 |
| A | 0.17 | 0.16 | 35192832 | 1301027181 |
| B | 0.17 | 0.16 | 35061760 | 1300855033 |
| A | 0.18 | 0.16 | 35176448 | 1301650953 |
| A | 0.18 | 0.17 | 35258368 | 1301640102 |
| B | 0.19 | 0.17 | 35176448 | 1301824558 |
