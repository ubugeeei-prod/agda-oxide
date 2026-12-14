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

The [power example](../../../../agda-oxide/semantics/jit/runtime/README.md#fixed-parameters)
was rejected by the baseline at the self reference. Agda 2.8.0
accepted it with `--double-check --no-libraries`. Native tests compare
the emitted host object against repeated multiplication for every
input from 0 through 15, including the empty product. At 16 the
result exceeds the supported range.

## Move the counter between fixed arguments

With the integrated CLI (SHA-256
`1794b7ae7fc5dbd13a57dda640019c9ebb9389ca09730054652278bdac25f5ff`),
run the program below. Also move the first formal and its actuals
to the middle and last positions while preserving the order of the
other two.

```agda
{-# OPTIONS --safe --without-K #-}
module fixed0 where
import Agda.Builtin.Nat as N
series : N.Nat → N.Nat → N.Nat → N.Nat
series N.zero a b = b
series (N.suc k) a b = N._+_ (N._+_ k a) (series k a b)
main : N.Nat → N.Nat
main n = series n (N.suc n) (N._*_ n n)
```

Agda 2.8.0 accepted all three sources with `--safe --double-check
--no-libraries --ignore-interfaces`. Run `ag2o run --nat INPUTS FILE`
and the executable from `ag2o build --nat -o app FILE` on the same
comma-separated list of 4,096 numbers. For i from 0 to 4095 use
n = 4096 − ((719 × i) mod 4097). Compare each result to
n² + n(n + 1) + n(n − 1)/2. All six outputs matched the independent
decimal results byte for byte (SHA-256
`b2c2f2d0db4134623e6aba867d487cc63f94362e6eae0079fc4a7082e973858d`).
Every run on `2,4097` exited with status 3 and empty standard output.
