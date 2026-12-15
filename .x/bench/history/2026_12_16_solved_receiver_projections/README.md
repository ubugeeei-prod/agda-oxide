# Solved receiver projections

[Decision 2133](../../../decisions/2133_solved_receiver_projections.md) · [Additions](additions.txt)

Agda 2.8.0 with an isolated library file and `--no-default-libraries`
accepted the original roots. Reference, cached, native and projection
modes each checked 65 definitions in `Checkers/Unifier.agda` and 141
in `Rules/Unification.agda`. Use `check --jobs 1 --diagnostics compact`
with includes for Agda Core `src`, Scope `src` and agda2hs `lib/base`.

A full replay of the 21 qualifying Agda Core roots passed in all
four modes. The remaining four roots use `{-# TERMINATING #-}` for
`fuel = More {{fuel}}`. They stay outside the checked set.
Reference mode also checked standard library `System/FilePath/Posix`
and `Data/Nat/Properties` with 10 and 2099 definitions respectively.

## Equivalent control

Repeat the reference check on `Checkers/TypeCheck.agda` with the
pinned development compiler on macOS arm64 under `/usr/bin/time -lp`.
A includes [partial constructor fields](../2026_12_16_partial_constructor_fields/README.md).
B adds the written-variable check and projected readback. Results
matched byte for byte within each series at 106 definitions.

The first series had a median elapsed regression from 0.995 to
1.270 s. Repeating the same order gave 0.790 and 0.785 s.
Across both series, median elapsed time rose 3.28% (0.915 to
0.945 s), median user time rose 0.58% (0.855 to 0.860 s),
median peak RSS fell 0.07% and median instructions rose 0.004%.
The change addresses correctness. Timing varied too much to draw
a speed conclusion.

| Series | Build | Wall s | User s | Peak RSS bytes | Instructions |
| ---: | --- | ---: | ---: | ---: | ---: |
| 1 | A | 0.98 | 0.92 | 66076672 | 6037391984 |
| 1 | B | 1.12 | 0.93 | 65912832 | 6062743522 |
| 1 | B | 1.42 | 0.95 | 65912832 | 6047641901 |
| 1 | A | 1.37 | 0.95 | 65978368 | 6042272460 |
| 1 | B | 1.51 | 0.94 | 65896448 | 6045177503 |
| 1 | A | 1.00 | 0.90 | 65994752 | 6042189251 |
| 1 | A | 0.99 | 0.91 | 65896448 | 6057528295 |
| 1 | B | 1.05 | 0.92 | 65912832 | 6039777985 |
| 2 | A | 0.77 | 0.75 | 65912832 | 6051470770 |
| 2 | B | 0.76 | 0.74 | 65798144 | 6033231086 |
| 2 | B | 0.78 | 0.75 | 65912832 | 6032975593 |
| 2 | A | 0.76 | 0.74 | 65896448 | 6032892490 |
| 2 | B | 0.79 | 0.76 | 65830912 | 6040266290 |
| 2 | A | 0.81 | 0.78 | 65945600 | 6035431244 |
| 2 | A | 0.85 | 0.81 | 66043904 | 6036639623 |
| 2 | B | 0.84 | 0.80 | 65912832 | 6036612756 |
