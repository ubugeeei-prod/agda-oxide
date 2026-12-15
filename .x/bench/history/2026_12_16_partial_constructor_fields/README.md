# Partial constructor fields

[Decision 2131](../../../decisions/2131_partial_constructor_fields.md) · [Additions](additions.txt)

Agda 2.8.0 with an isolated library file and `--no-default-libraries`
accepted `Agda/Core.agda` and `Agda/Core/Checkers/TypeCheck.agda`.
Reference, cached, native and projection modes each checked 0 and
106 definitions respectively. Run `check --jobs 1 --diagnostics compact`
with includes for Agda Core `src`, Scope `src` and agda2hs `lib/base`.

## Equivalent control

Repeat the reference check on `Checkers/Converter.agda` with the pinned
development compiler on macOS arm64 under `/usr/bin/time -lp`.
A includes [pattern lambda instances](../2026_12_16_pattern_lambda_instances/README.md).
B adds both partial constructor changes. Results matched byte for
byte at 84 definitions. Median elapsed time moved from 0.390 to
0.395 s. Median user time remained at 0.38 s, median peak RSS fell
0.09% and median instructions rose 0.03%.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.39 | 0.38 | 46661632 | 2986289927 |
| B | 0.42 | 0.39 | 46645248 | 2988413772 |
| B | 0.39 | 0.38 | 46563328 | 2986932194 |
| A | 0.39 | 0.37 | 46678016 | 2985926532 |
| B | 0.40 | 0.38 | 46743552 | 2986955459 |
| A | 0.39 | 0.38 | 46645248 | 2986568379 |
| A | 0.40 | 0.38 | 46694400 | 2985939583 |
| B | 0.39 | 0.37 | 46612480 | 2985798447 |
