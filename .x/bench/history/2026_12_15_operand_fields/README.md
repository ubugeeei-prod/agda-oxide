# Operand constructor fields

[Terms](../../../../agda-oxide/semantics/core/term/term.ml) · [Decision](../../../decisions/1353_operand_type.md)

Stage 3 of the operand split: the fields of a constructor value hold
operands. Release builds of `fb19ce3d0` with and without the change, on a
loaded arm64 macOS machine. Both executables have a `__TEXT` segment of
9,289,728 bytes. The `__text` section grew from 7,751,468 to 7,752,300
bytes, by 832 bytes, for the new list helpers that replace `List.rev`,
`List.exists`, `List.for_all` and `List.combine` over fields. Each row
gives the minimum of three runs, interleaved with the other build, and the
peak footprint of that run.

| Input | Without, instructions | With, instructions | Change | Peak footprint (MB) |
| --- | ---: | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 51,148,781,899 | 51,149,264,061 | +0.00% | 406.4 → 406.6 |
| `Cubical.Algebra.AbGroup.Base` | 48,022,428,288 | 48,019,667,838 | −0.01% | 397.1 → 396.8 |
| `Cubical.Foundations.Prelude` | 182,623,892 | 183,506,632 | +0.48% | 16.2 → 16.2 |
| LIS with the duplicated clause | 79,859,380 | 80,083,959 | +0.28% | 12.2 → 12.2 |
| `Dup1000` | 52,723,570 | 52,881,273 | +0.30% | 6.9 → 6.9 |

All rows lie within the run-to-run variation of one binary on this
machine. The three runs of the baseline spread by 1.6% on `Prelude`, 2.2%
on the LIS repro and 0.9% on `Dup1000`. The record is unboxed, so an
operand list has the representation of the value list it replaces, and
each helper allocates exactly as the standard function it replaces.

## Differential

The 28 Cubical modules of the
[stage 1 differential](../2026_12_14_operand_type/README.md) gave the same
first line and exit status with both builds: 24 checked and 4 failed. The
total instruction ratio over the 24 checked modules was 1.0008, with two
processes running beside other builds. The change was then rebased onto
`9af44882f`. That head passes the release core, elaboration, JIT, fixture
and playground suites, `@lint`, `@self`, `@fmt`, `@.x/verify/runtest` and
the dev build.
