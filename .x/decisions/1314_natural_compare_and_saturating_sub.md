# Prove natural's compare and saturating subtraction exact

[`natural.mli`](../../lib/natural/natural.mli) documents that `sub`
saturates at zero. [`natural.ml`](../../lib/natural/natural.ml) decides
saturation with `compare`, which orders by length and then by
`String.compare`, and otherwise runs one borrow pass over the digits of x.
[`1312`](1312_natural_canonical_and_add.md) and
[`1313`](1313_natural_schoolbook_multiplication.md) covered `add` and
`mul`.

## compare

`order` compares lengths first and then, for equal lengths,
`compare-digits`. The first differing byte from the most significant
decides, which is the last differing digit in the least-significant-first
model.

* `digits-agree`: on equal-length digit lists, `compare-digits` is the
  numeric order. A smaller more significant part decides whatever the low
  digits are (`dominate`).
* `shorter-less`: a canonical number with fewer digits is smaller.
* `order-agrees`: on canonical encodings, `compare` is the numeric order.

## sub

`sub-loop` follows the loop over the digits of x. It computes
`v = x - y - borrow`, with a digit of y past its end read as 0, and stores
`v + k` with a borrow of one when `v` is negative. `sub` answers zero unless
`compare` finds `x > y`, and otherwise trims the loop's output.

* `borrowed-digit`, `sub-loop-digits`: every stored digit is below the base.
* `sub-loop-value`: whenever `y + borrow ≤ x`, the loop writes
  `x - y - borrow` exactly. In each step `dominate` shows that the rest of
  y and the new borrow still fit the rest of x.
* `sub-value`, `sub-canonical`: `sub` is exact subtraction saturated at
  zero, published as a canonical encoding.
* `borrow-across-byte`, `saturates`: `256 - 1` and `5 - 9`, by evaluation.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (316 definitions). ag2o rejected two
mutations: a borrow that is dropped, and a digit comparison with its
operands swapped. A new case in `natural_test.ml` subtracts across n bytes
for n up to 40, checks saturation and `x - x = 0`, and checks `compare` on
the same values.

These are specification proofs about a model and an executable conformance
case, not a refinement proof for the OCaml loop.
