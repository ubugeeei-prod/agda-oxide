# Prove natural's decimal printing exact

[`natural.mli`](../../lib/natural/natural.mli) documents that `to_string`
prints decimal digits without leading zeros.
[`natural.ml`](../../lib/natural/natural.ml) divides by 10^9 until zero.
It prints the most significant chunk with `string_of_int` and every other
chunk with `%09d`, and prints `"0"` for zero.

## Model

* `Base.digits-of`: `go` keeps the low digit of each `div_mod` and
  continues with the quotient until zero. `high-smaller` shows the carry of
  a positive number is smaller, so the number itself is enough fuel.
  `digits-of-value` and `digits-of-canonical`: the result is the value's
  canonical digit list. `digits-of-unique` follows from `canonical-unique`.
* `ToString d c` takes the decimal base `2 + d` and the chunk base
  `2 + c` with the hypothesis that a chunk is nine decimal digits.
  `chunk-is-billion` checks that hypothesis for natural.ml's 10 and 10^9.
  `render` prints the top chunk's digits trimmed, as `string_of_int`
  does, and every lower chunk's nine digits, as `%09d` does.
* `to-string-value`, `to-string-canonical`: the printed digits have the
  value and no leading zero. `to-string-unique`: they are the unique
  canonical decimal encoding of the value. `to-string-zero`: zero prints
  `"0"`.

## A second ag2o resource limit

Both bases are parameters. ag2o stops with `checking resource budget
exhausted` on

```agda
direct : ∀ v → 100000 * v ≡ 100000 * v
direct v = refl
```

and on any literal from 10^5 upward. The same lemma passes with 1000, and
Agda 2.8.0 accepts every size. A product of a literal with a variable
appears to unfold the multiplication one step per unit of the literal. An
instance of the model at the literal bases 10 and 10^9 produces such
products, through `Decimal.pow 9 * v` and `Chunks.k * v`.
[`1325`](1325_natural_machine_conversions.md) records the earlier
resource repro at `pow 4`, which may share this cause.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (1,077 definitions, counting the
module instances) in 11–14 s per mode. ag2o rejected two mutations: an
inner chunk printed with eight digits, and a zero that yields a digit. A
new case in `natural_test.ml` round-trips values at every chunk border,
including inner chunks that need padding zeros. It also checks `"0"`, and
round-trips the largest value with no leading zero.
