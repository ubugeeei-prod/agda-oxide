# Relate the division shift to bitwise operations

[0786](0786_nat128_byte_shift.md) splits an integer below 512 by
comparison with 256 and at most one subtraction. The implementation
writes the low byte with `land 255` and forwards the carry with `lsr 8`.
Use a fixed-width, least-significant-bit-first register model in
[`nat128.agda`](../../lib/nat128/nat128.agda), following the bit order
in [the static map specification](../../lib/static_map/static_map.agda).
Logical shifts insert zeroes at the high end. Masking acts bit by bit.

`Register.partition` reconstructs a register from the result of shifting
by `k` and the result of masking off all but the low `k` bits.
`low-fits` bounds the masked value by the corresponding power of two.
Uniqueness of the quotient and reduced remainder then identifies both
parts with the arithmetic split. `append-bit` applies this argument to
every byte and incoming bit, including any number of high padding zeroes.

The dividend is read in the opposite direction to carry propagation.
`input-bit` identifies the bit selected by a shift and a mask of one.
`consume-byte` proves that reading positions seven down to zero multiplies
the previous prefix by 256 and adds the value of this byte.

Agda 2.8.0 with `--double-check --ignore-interfaces` and agx check these
proofs under `--safe --without-K`. They relate arithmetic to bit-vector
semantics. Verification of compiled instructions, mutable buffer access
and the subtraction loop remains separate work.
