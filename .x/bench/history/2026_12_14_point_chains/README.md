# Chains of completed point clauses

[Decision 1247](../../../decisions/1247_point_chains.md) · [Measurements](pairs.csv)

On arm64 macOS with OxCaml 5.4.0+ox, compare 6772da08 (842)
to the extended endpoint walk (843). Use the [previous 256 functions](../2026_12_14_nested_points/README.md#equal-output)
with the module named `pairs` and the path `inc (dec x) ≡ x`.
Agda 2.8.0 double-checked the control. Alternate execution order,
discard the first pair, and compare all subsequent outputs to the
first (261 definitions).

```sh
/usr/bin/time -lp ag2o check --no-libraries --jobs 1 --diagnostics compact pairs.agda
```

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall ms | 10 | 10 |
| User ms | 10 | 10 |
| Peak RSS bytes | 20,201,472 | 20,201,472 |
| Retired instructions | 145,265,073 | 145,184,234 |

The control showed no measurable change in elapsed time. The
instruction count fell by 0.06%.

For a depth probe, take the [first test](../../../../agda-oxide/semantics/elab/clauses/clauses_test.ml).
Start with `x` and wrap it in alternating constructors, first `inc`
then `dec`, to depths 2, 3, 5, 9, 17, 33 and 65. Use the resulting
term as the left endpoint and `x` as the right. In the negative
cases change the `dec` clause to return `true`. Match each filename
to its module name. Use Agda 2.8.0 with
`--no-libraries --double-check --ignore-interfaces -i .` and
`ag2o check --no-libraries --diagnostics compact --eval-mode MODE`.
All four modes agreed with Agda on all seven acceptances and seven
rejections. With `--max-steps 500`, the depth 65 positive case
stopped with resource status 3.
