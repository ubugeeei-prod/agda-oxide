# Prove that Json.integer reads exactly the in-range integer lexemes

[`json.mli`](../../lib/json/json.mli) documents that `integer` accepts
only integer lexemes in the machine range, with no rounding.
[`json.ml`](../../lib/json/json.ml) first refuses lexemes longer than 20
bytes and lexemes that contain `.`, `e` or `E`, then calls
`int_of_string_opt`. Two questions were open. Could the length guard
refuse an integer that `int_of_string_opt` would read? Is a lexeme with
a fraction or exponent refused even when its value is an integer?

## Model

`Integers` reads an RFC 8259 lexeme through its sign and digits: the digit
0, or a nonzero leading digit and the rest. A fraction or an exponent makes
a separate `fractional` lexeme. `int_of_string_opt` is modeled as exact
decimal reading (`horner`) followed by a check against the 63-bit range:
a magnitude up to `max_int`, or up to `max_int + 1` after a minus sign.
The standard library itself is not modeled.

* `fraction-refused`: no rounding. A fraction or an exponent is refused
  whatever its value.
* `horner-grows`, `shift-more`: k digits after an accumulator give at least
  `acc · 10^k`.
* `short-digits`, `short-lexeme`: an in-range magnitude has at most 19
  digits, because twenty digits without a leading zero are at least 10^19,
  which is past 2^62. An in-range lexeme therefore has at most 20 bytes.
* `integer-in-range`, `integer-out-of-range`: on every integral lexeme
  `integer` returns the exact value in range and nothing outside it. The
  20-byte guard loses nothing.
* `max-int-read`, `min-int-read`, `past-max-refused`: the boundaries, by
  evaluation.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (209 definitions). ag2o rejected two
mutations: a 19-byte guard, and a negative bound one too large. A new case
in `json_test.ml` checks that `min_int` takes exactly 20 bytes. It reads
the boundaries and `-0`, and requires refusal one past each bound, for
20-digit values, and for integral values written with a fraction or an
exponent.

These are specification proofs about a model of the lexeme and of
`int_of_string_opt`, plus an executable conformance case. They do not
prove that the standard-library function matches the model.
