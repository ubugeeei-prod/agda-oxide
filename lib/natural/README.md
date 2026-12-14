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
`zero-empty` that zero has only the empty encoding. The
[tests](natural_test.ml) compare every operation with
[`Nat128`](../nat128/README.md) below 2¹²⁸, whose algorithms are modelled
there, and check the division equation and the bound beyond it. Exactness
of the variable-width arithmetic itself is tested, not proved.
