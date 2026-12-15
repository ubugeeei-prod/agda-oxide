# Erased constructor parameters and nested record fields

[Decision 2116](../../../decisions/2116_erased_constructor_parameters.md) · [Additions](additions.txt)

The original Agda Core `Syntax/Strengthening.agda` passed Agda 2.8.0
with an isolated library file and `--no-default-libraries`. It also
passed the reference, cached, native and projection evaluators at
38 definitions using `check --jobs 1 --diagnostics compact` and includes
for Agda Core `src`, Scope `src` and agda2hs `lib/base`.

## Equivalent control

On macOS arm64 with the pinned development compiler, compare
`87763129` (A) with both erasure changes (B). Run the same check on
`Syntax/Weakening.agda` in reference mode with `/usr/bin/time -lp`.
All eight results matched byte for byte at 43 definitions. Median user
time stayed at 0.15 s. Median elapsed time moved from 0.160 to 0.165 s,
instructions rose 0.06% and peak RSS fell 0.21%. No speedup is inferred.

| Build | Wall s | User s | Peak RSS bytes | Instructions |
| --- | ---: | ---: | ---: | ---: |
| A | 0.17 | 0.15 | 34521088 | 1256490036 |
| B | 0.17 | 0.15 | 34439168 | 1256814787 |
| B | 0.17 | 0.16 | 34471936 | 1257415730 |
| A | 0.16 | 0.15 | 34537472 | 1257477030 |
| B | 0.16 | 0.15 | 34357248 | 1256283235 |
| A | 0.16 | 0.15 | 34537472 | 1255937285 |
| A | 0.16 | 0.15 | 34488320 | 1256307491 |
| B | 0.16 | 0.15 | 34439168 | 1258036401 |
