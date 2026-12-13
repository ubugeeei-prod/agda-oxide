# Primitive recursion with fixed parameters

The [triangular sum driver](../2026_12_14_tail_calls/tail_calls.ml)
has two equivalent recurrences. The unary version adds the successor
of the index to the previous sum. The new version adds a fixed lower
bound to the index and accepts a starting sum after the counter.
The caller supplies 1 and 0 respectively.

```sh
dune exec .x/bench/history/2026_12_14_tail_calls/tail_calls.exe -- --primitive
dune exec .x/bench/history/2026_12_14_tail_calls/tail_calls.exe -- --fixed
```

Use Apple Silicon, OxCaml 5.4.0+ox and Cranelift 0.134.0. Run
the [control](control.csv) at a18f6fcb with `--primitive`, then
the candidate with [unary](unary.csv) and [fixed](fixed.csv)
parameters. Follow the [earlier protocol](../2026_12_14_primitive_recursion/README.md)
with five alternating pairs per source and four timed batches of
4,096 inputs per sample. Compare every result to n(n + 1)/2. The
table reports median process CPU milliseconds and OCaml allocations
in bytes, excluding Rust allocations and mappings.

| Backend | Preparation | Control ms / bytes | Unary ms / bytes | Fixed ms / bytes |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 94.261 / 144,464 | 95.302 / 146,608 | 98.508 / 151,728 |
| Portable | Reused | 94.704 / 131,664 | 94.974 / 131,664 | 97.997 / 131,664 |
| Native | Fresh | 6.759 / 192,368 | 6.828 / 194,512 | 6.752 / 199,632 |
| Native | Reused | 6.021 / 131,248 | 6.040 / 131,248 | 6.070 / 131,248 |

The unary control retains its 156-byte native body but allocates
536 more OCaml bytes per preparation on either backend. The
three-argument helper emits 176 bytes. Reuse allocations stayed
constant. The portable fixed version ran more slowly here. Small
timing differences on this shared machine are inconclusive.

The [power example](../../../../agda-oxide/jit/README.md#fixed-parameters)
was rejected by the baseline at the self reference. Agda 2.8.0
accepted it with `--double-check --no-libraries`. Native tests compare
the emitted host object against repeated multiplication for every
input from 0 through 15, including the empty product. At 16 the
result exceeds the supported range.
