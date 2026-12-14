# Unary definitions with no argument pattern

In the [power example](../../../../agda-oxide/semantics/jit/runtime/README.md#fixed-parameters)
replace the final clause with each of the following definitions in turn.

```agda
main n = pow 2 n
main = pow 2
main = λ n → pow 2 n
```

Agda 2.8.0 accepted all three with `--safe --double-check --no-libraries
--ignore-interfaces`. At 56a38c01 the partial application stopped at
“expected an exhaustive natural function”. After [decision 1213](../../../decisions/1213_unary_bodies.md),
all three produced identical `ag2o dump clif --nat` bytes on Apple Silicon
(SHA-256 `eeca2cf52680d4a30912df204ae6419d454ccb591c15fe45a80c3c435996dcf5`).
For the comma-separated inputs 0 through 61, both `ag2o run --nat` and
the program from `ag2o build --nat` matched the decimal integers 2ⁿ, one
per line. All six runs on `5,62` exited with status 1 and empty stdout.

## Preparation and execution

Run the [triangular sum driver](../2026_12_14_tail_calls/tail_calls.ml)
with no arguments at 56a38c01 and again after the change. Then use
`--partial` to replace `main n = sum 0 n` by `main = sum 0`.
Each sample checks four batches of 4,096 results on OxCaml 5.4.0+ox
and Cranelift 0.134.0. The table gives medians over five samples in
process CPU milliseconds and OCaml bytes, excluding Rust allocations
and executable mappings.

| Backend | Preparation | [Before](before.csv) | [Explicit](explicit.csv) | [Partial](partial.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 73.489 / 148,016 | 75.678 / 148,016 | 76.245 / 148,464 |
| Portable | Reused | 73.788 / 131,568 | 75.930 / 131,568 | 75.911 / 131,568 |
| Native | Fresh | 7.903 / 191,408 | 7.981 / 191,408 | 7.918 / 191,856 |
| Native | Reused | 7.391 / 131,248 | 7.292 / 131,248 | 7.272 / 131,248 |

Partial application costs 112 extra OCaml bytes per preparation.
Reuse allocations and the 152-byte native body size were unchanged.
Portable times increased about 3% even on reuse of the explicit program.
These sequential runs on a shared host cannot isolate that difference.
