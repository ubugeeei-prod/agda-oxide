# Prove natural's canonical uniqueness and exact addition

`2ec7f023` replaced the 128-bit fallback with
[`lib/natural`](../../lib/natural/natural.ml). It stores numbers as
big-endian bytes without a leading zero byte and bounds them by
`max_bytes = 4096`. [`natural.agda`](../../lib/natural/natural.agda)
proved only that trimming keeps the value and yields a canonical list.
Its arithmetic was tested against Nat128 below 2^128 and not proved.

## A base of at least two

`Base b` works in base `k = 2 + b`, with digits listed from the least
significant, so the leading zeros of the implementation are trailing zeros
here. `Bytes = Base 254` is the instance with `k = 256`, and `bytes-value`
equates its value with the existing `decode`. Stating the proofs for a
variable base keeps the literal 256 from unfolding.

* `divide`, `low`, `high`: `v land 255` and `v lsr 8`, computed by counting
  up to `v`. `low-high` gives `v = low + k · high` with `low < k`.
* `split-unique`, `low-exact`: the split is unique, so the computed digit
  and carry are those of any split.
* `high-below`: `v < k · (c + 1)` bounds the carry by `c`.
* `canonical-unique`: two canonical lists of digits below the base with
  the same value are the same list. `natural.mli` relies on this for its
  claim that structural equality, hashing and copying agree with numeric
  equality.
* `value-below`, `value-above`: n digits hold less than `k^n`, and a
  canonical list of n + 1 digits holds at least `k^n`.
* `canonical-published`: trimming and the bound check publish a canonical
  list of the same value exactly when the value is below `k^B`. Otherwise
  they refuse.

## add

`add-loop` follows the loop of `add`: `1 + max lx ly` positions from the
least significant. Each takes `v = digit x + digit y + carry`, with digits
past the end read as 0, stores `low v` and carries `high v`.

* `carry-bound`: the carry never exceeds one.
* `add-loop-value`: the loop writes exactly `x + y`.
* `add-published`: `add` publishes the canonical sum when it fits
  `max_bytes` and refuses exactly when it does not.
* `carry-into-byte`, `carry-past-bound`: `255 + 1` by evaluation, within
  the 4,096-byte bound and past a one-byte bound.

The prelude gained the multiplication and monotonicity lemmas these proofs
need.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (166 definitions). Every
specification still checks with ag2o after the prelude change. ag2o
rejected two mutations: a loop one position short, and a wrap that adds
two to the carry. A new case in `natural_test.ml` adds one to n bytes of
`0xff` for n up to 40. It checks the sum and adding zero, that a leading
zero digit yields the same value, and the sum that reaches the bound
exactly.

## Open questions

`sub`, `mul` and `div_mod` are modeled in later records. `compare`,
`of_int`, `to_int`, `of_digits` and `to_string` are not modeled.
