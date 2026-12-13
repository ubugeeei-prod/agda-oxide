# Generalized codomain scopes

Compare the pinned OxCaml build at `e55ef9fa` and the same build with
[1218](../../../decisions/1218_family_scope.md). Use a scratch copy of
`equality` at `efb85fca746f2164fd345c0ef3345f0167980d3f`. Copy `src` to
`temp` and put the library file there with `include: .`. Keep lines
1–634 of `Equality.agda` as `temp/eq_explicit.agda`. Change the module
name to `eq_explicit` and add `      {f : A → B} →` immediately below
`cong-canonical :` so both builds can finish. Agda 2.8.0 accepts this
control. The SHA-256 of the input is
`487bafd52dd1ff1c8d8f8379e3388390620711ec5f9eac9e8c8c30990ca8e8cd`.

Run five alternating fresh-process pairs with `/usr/bin/time -lp` and
`ag2o check --jobs 1 --diagnostics compact --include temp temp/eq_explicit.agda`.
All ten standard outputs and warning diagnostics matched byte for byte
(288 definitions, one OpenImportPrivate warning). See [raw pairs](pairs.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.02 | 0.02 |
| User seconds | 0.02 | 0.02 |
| Peak RSS bytes | 21,381,120 | 21,364,736 |
| Retired instructions | 202,912,194 | 202,800,096 |

The first changed run regressed to 0.60 s wall and 216,275,999
instructions. Subsequent runs took 0.02 s each. The medians support
no speed claim. This control measures surrounding elaboration cost.
The inferred version fails on the baseline and is excluded from timing.
