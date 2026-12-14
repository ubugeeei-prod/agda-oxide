# Prove natural's long division exact

[`natural.mli`](../../lib/natural/natural.mli) documents that `div_mod`
returns `None` exactly for a zero divisor.
[`natural.ml`](../../lib/natural/natural.ml) divides byte by byte. It
brings each byte down with `shift_in`, binary-searches the largest digit
whose multiple `scale y q` does not exceed the current remainder, and
subtracts that multiple with `sub`. Records
[`1312`](1312_natural_canonical_and_add.md),
[`1313`](1313_natural_schoolbook_multiplication.md) and
[`1314`](1314_natural_compare_and_saturating_sub.md) covered `add`,
`mul`, `compare` and `sub`.

## Model

* `scale` is the one-byte multiplication pass. `scale-row` shows that it is
  the row of `mul` over an empty window, so `scale-value` follows from
  `row-value`.
* `shift-in` is `256 · r + byte`, canonical.
* `search` and `probe` follow the binary search. Below `high` it probes
  the middle `(low + high + 1) / 2` and keeps the half that can hold the
  answer. Explicit fuel bounds the recursion.
* `div-step` and `div-loop` process the bytes from the most significant.
  They recurse on the least significant digit last, as the loop over
  `i = 0 .. lx - 1` does. `div-mod` answers `nothing` for a zero divisor
  and `(0, x)` when `x < y`. Otherwise it trims the loop's quotient.

## Proofs

* `middle-above`, `middle-below`: the probed middle lies in
  `low + 1 .. high`.
* `search-found`: with `test low` true, and the top or a failing successor
  above `high`, the search returns a passing digit. That digit is the top
  digit, or its successor is a digit that fails. The fuel `k` never runs
  out.
* `Test.passes-sound`, `passes-complete`, `fails-sound`: through
  `order-agrees` and `scale-value`, the search's test is `y · q ≤ current`.
* `step-valid`, `div-loop-valid`: the current value is below `k · y`, so
  the top digit always bounds the search. Each step keeps
  `x = q · y + r` with `r < y` and the remainder canonical.
* `div-mod-exact`: for a nonzero canonical divisor, `div_mod` returns a
  canonical quotient and remainder with `x = q · y + r` and `r < y`.
  `div-mod-zero`: a zero divisor, which is canonically empty, is refused.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (472 definitions). The whole
`natural.agda` takes about 17 s per mode on the loaded development machine.
An evaluated division of 256 by 3 took 76–125 s per mode, because the
model's digit split counts up to every probed product. It was removed, and
the executable case covers concrete divisions. ag2o rejected two mutations:
a search that keeps the failed middle, and a search that stops one digit
short of the top. A new case in `natural_test.ml` divides n-byte values by
powers, by all-ones values, and by values with a high leading byte, for n
up to 12. It checks the equation and the reduced remainder, refusal of a
zero divisor, and `(0, x)` for `x < y`.

These are specification proofs about a model and executable conformance
cases, not a refinement proof for the OCaml code. `of_int`, `to_int`,
`of_digits`, `to_string`, `of_word` and `low_word` remain unmodeled.
