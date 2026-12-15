# Operand environments

[Terms](../../../../agda-oxide/semantics/core/term/term.ml) · [Decision](../../../decisions/1353_operand_type.md)

Stage 2 of the operand split: closure environments, the evaluator's
environment and the elaborator's context environment hold operands.
Release builds of `01ae97e23` with and without the change, on a loaded
arm64 macOS machine. Both executables have a `__TEXT` segment of 9,027,584
bytes. Each Cubical row gives the minimum of three runs, interleaved with the
other build. The repros ran once.

| Input | Without, instructions | With, instructions | Change |
| --- | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 51,309,874,085 | 51,405,361,788 | +0.19% |
| `Cubical.Algebra.AbGroup.Base` | 48,527,644,049 | 48,362,090,123 | −0.34% |
| `Cubical.Foundations.Prelude` | 186,480,934 | 185,871,151 | −0.33% |
| LIS with the duplicated clause | 83,414,118 | 80,206,213 | −3.85% |
| `Dup1000` | 55,333,257 | 53,896,185 | −2.60% |

All rows lie within the run-to-run variation of one binary on this machine.
The only new allocation is one extra cons cell where a unary direct call
used one list as both its environment and its argument list. It is too
small to show in these rows.

## Differential

The 28 Cubical modules of the
[stage 1 differential](../2026_12_14_operand_type/README.md) gave the same
first line and exit status with both builds: 24 checked and 4 failed. The
total instruction ratio over the 24 checked modules was 0.9996. The release
core, elaboration, JIT, fixture and playground suites pass, as do `@lint`,
`@self`, `@.x/verify/runtest` and the dev build.
