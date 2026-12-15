# Operand type for application arguments

[Terms](../../../../agda-oxide/semantics/core/term/term.ml) · [Decision](../../../decisions/1353_operand_type.md)

Release builds of `17c6c25c` with and without the change, built on a
loaded arm64 macOS machine with OxCaml 5.4.0+ox. Both executables have a
`__TEXT` segment of 8,765,440 bytes. The files are 15,216,792 and
15,216,760 bytes, and their contents differ. Each row gives the minimum of
three runs, interleaved with the other build. Repro modules ran once.

| Input | Without, instructions | With, instructions | Change | Peak footprint (MB) |
| --- | ---: | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 50,737,218,607 | 50,685,730,198 | −0.10% | 409.2 → 409.9 |
| `Cubical.Algebra.AbGroup.Base` | 47,837,980,103 | 47,833,325,698 | −0.01% | 400.6 → 401.4 |
| `Cubical.Foundations.Prelude` | 183,254,987 | 184,176,956 | +0.50% | 16.3 → 16.2 |
| LIS with the duplicated clause | 80,864,976 | 80,966,538 | +0.13% | 12.2 → 12.2 |
| `Dup1000` | 53,881,876 | 54,054,512 | +0.32% | 6.9 → 7.1 |

All differences lie within the run-to-run variation of a single binary on
this machine.

## Differential

Each of 28 Cubical modules was checked by a separate process with each
build. The modules were every second module that checked in the
[lossy differential](../2026_12_14_lossy_equal_spines/README.md), plus
four that failed there. All 28 gave the same first line and exit status:
24 checked and 4 failed. Over the 24 checked modules the total instruction
ratio was 1.0001. The release core, elaboration, JIT, fixture and
playground suites pass, as do `@lint`, `@self`, `@.x/verify/runtest` and
the dev build.
