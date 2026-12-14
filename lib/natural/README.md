# Arbitrary-precision naturals

[`Natural`](natural.mli) stores a value as big-endian bytes without a
leading zero byte; zero is the empty string. Equal numbers therefore have
equal strings, so structural equality, hashing and snapshot copies agree
with numeric equality. Order compares lengths, then bytes.

Values are bounded by [`max_bytes`](natural.mli), 4,096 bytes or 32,768
bits. Addition, multiplication and parsing return `None` past the bound.
Subtraction saturates at zero. `div_mod` returns `None` exactly for a zero
divisor. Multiplication, division and decimal printing are schoolbook and
quadratic in the byte length, so the bound also bounds their work.

[`natural.agda`](natural.agda) models the encoding as base-256 digits.
`trim-decode` shows that dropping zero digits at the most significant end
keeps the value, `trim-canonical` that the result is canonical,
`trim-canonical-identity` that a canonical encoding is unchanged, and
`zero-empty` that zero has only the empty encoding. Its `Base` module works
in every base of at least two and proves that canonical encodings of equal
values are equal and that n digits hold less than k^n. It also models the
loops of `add`, `mul`, `compare`, `sub`, and `div_mod` and proves them exact.
`add` and `mul` publish the canonical result within `max_bytes` and refuse
exactly past it. `compare` is the numeric order, and `sub` saturates at zero.
`div_mod` returns `x = q * y + r` with `r < y` and refuses only a zero
divisor. The [tests](natural_test.ml) compare every operation with
[`Nat128`](../nat128/README.md) below 2¹²⁸ and check carries, borrows,
searched digits, and the bound beyond it. These are proofs about a model;
they do not show that the OCaml loops refine it.
