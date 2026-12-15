# Operand forcing discipline

[Terms](../../../../agda-oxide/semantics/core/term/term.ml) · [Decision](../../../decisions/1353_operand_type.md)

The first step of stage 4 of the operand split. Every read of an operand
now goes through `Eval.force_operand` or `Eval.read_cell`, which still
return the value. Release builds of `5d50ca721` with and without the
change, on a loaded arm64 macOS machine. Both executables have a `__TEXT`
segment of 9,322,496 bytes. Each row gives the minimum of three runs,
interleaved with the other build, and the peak footprint of that run.

| Input | Without, instructions | With, instructions | Change | Peak footprint (MB) |
| --- | ---: | ---: | ---: | ---: |
| `Cubical.Data.Int.Properties` | 49,374,549,904 | 49,512,139,163 | +0.28% | 383.1 → 395.0 |
| `Cubical.Algebra.AbGroup.Base` | 46,314,878,223 | 46,310,961,407 | −0.01% | 380.7 → 380.5 |
| `Cubical.Foundations.Prelude` | 183,929,930 | 183,519,479 | −0.22% | 16.2 → 16.2 |
| LIS with the duplicated clause | 80,012,165 | 79,958,271 | −0.07% | 12.2 → 12.3 |
| `Dup1000` | 52,796,203 | 52,842,854 | +0.09% | 6.9 → 6.9 |

`Int.Properties` is the one input outside run-to-run variation, and it
reproduced over six more runs of each build. Builds with an at-exit
`Gc.quick_stat` report showed what changed. The program allocated 63,617
more minor words, 0.007% of 876,469,301, and promoted 295,341 more words,
0.26%. The extra promotion moves the point where the one-shot check lowers
its space overhead, as decision 0506 describes. With
`OCAMLRUNPARAM=o=120` fixing the overhead, both builds retired
51.02 G instructions and the peak footprint differed by 4.3 MB, 1.2%. The
extra minor words come from closures that now also capture the store. An
earlier draft also allocated closures in `arguments_of`, in two argument
folds and in four elaborator helpers. Those now use loops that take the
store as an argument.

## Differential

The 28 Cubical modules of the
[stage 1 differential](../2026_12_14_operand_type/README.md) gave the same
first line and exit status with both builds: 24 checked and 4 failed. The
total instruction ratio over the 24 checked modules was 0.9997, and the
total peak RSS ratio was 0.9972.
