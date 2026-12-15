# Demand calls in the projection mode

[Evaluator](../../../../agda-oxide/semantics/core/eval/eval.ml) · [Decision](../../../decisions/1367_projection_demand.md)

Release builds of `913c8eae` with and without the change, checking with
`--eval-mode projection` on a loaded arm64 macOS machine.

## Repros

| Input | Before | Instructions | After | Instructions |
| --- | --- | ---: | --- | ---: |
| `walk 30` through both arms of `if_then_else_` ([Agda Markdown](../2026_12_14_agda_markdown/README.md)) | budget exhausted | 81,506,552,709 | checked | 50,857,188 |
| `Dup30` ([demanded operands](../2026_12_14_demanded_operands/README.md)) | budget exhausted | 75,250,679,301 | checked | 50,930,541 |
| LIS with the duplicated clause | budget exhausted | 86,110,730,921 | checked | 81,303,139 |

In the reference mode, `walk 30` took 64,992,564 instructions before the
change and 65,080,691 after.

## Unaffected work

Each row gives the minimum of three runs, interleaved with the other build.

| Module | Before | After | Change | Peak footprint (MB) |
| --- | ---: | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 51,508,076,690 | 51,481,820,490 | −0.05% | 422.5 → 425.4 |
| `Cubical.Algebra.AbGroup.Base` | 48,397,655,721 | 48,398,303,193 | 0.00% | 393.3 → 386.5 |

## Differential

The 28 Cubical modules of the
[operand type differential](../2026_12_14_operand_type/README.md) were
checked in the projection mode, each by a separate process. All 28 gave
the same first line and exit status with both builds: 24 checked and 4
failed. The total instruction ratio over the 24 checked modules was
1.0037. The release core, elaboration, JIT, fixture and playground suites
pass, as do `@lint`, `@self` (which checks the colocated specifications
in all four evaluation modes), `@.x/verify/runtest` and the dev build.
