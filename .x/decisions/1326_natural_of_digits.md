# Prove natural's digit reading exact

[`natural.mli`](../../lib/natural/natural.mli) documents `of_digits`. It
reads digits in radix 2 to 16, optionally separated by single underscores,
and returns `None` for malformed input or a value beyond the bound.
[`natural.ml`](../../lib/natural/natural.ml) implements it as one loop that
calls `mul value radix` and then `add … digit` for each digit.

## Model

`Numerals` works over character codes. `digit-of` follows the `match`
over `'0'..'9'`, `'A'..'F'` and `'a'..'f'`, and gives 16 otherwise.
`loop`, `skip-or-digit`, `scaled` and `added` follow the loop. An
underscore directly after a digit is skipped. Any other character must be a
digit below the radix. Each digit goes through two checked steps, and the
input must end after a digit. By `mul-published` and `add-published` of
[`1313`](1313_natural_schoolbook_multiplication.md) and
[`1312`](1312_natural_canonical_and_add.md), each step refuses exactly
when its result reaches `2^(8 · max_bytes)`. `checked L` stands for that
limit. `parse` is the same grammar and value with no bound.

## Proofs

* `parse-grows`: the accumulator only grows.
* `loop-exact`: the bounded loop is the unbounded parse with its result
  checked against the limit. A refusal from `mul` or `add` happens exactly
  when the final value reaches the limit, so malformed input and an
  oversized value are the only refusals.
* `empty-refused`, `leading-underscore`, `doubled-underscore`: an empty
  input, a trailing underscore, a leading underscore and two adjacent
  underscores are refused. An underscore is not a digit in any radix up to
  16.
* `digit-any-state`, `separator-neutral`: an underscore between two digits
  does not change the value.
* `radix-small`, `radix-large`: radixes outside 2 .. 16 are refused.
* `ten`, `fifteen`, `at-limit`: `"1_0"`, `"f"`, and a value equal to the
  limit, by evaluation.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (616 definitions) in 14–22 s per
mode on the loaded development machine. ag2o rejected two mutations: a
skipped underscore that leaves the reader after a digit, and a bound one
too large. A new case in `natural_test.ml` checks radix refusals, digits
at or above the radix, both cases of hexadecimal letters, neutral
separators, and the malformed forms.

These are specification proofs about a model at the value level and an
executable conformance case.
