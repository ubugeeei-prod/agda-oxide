# Subtraction across byte boundaries

Extend [the shift pass](0786_nat128_byte_shift.md) with the other
buffer operation used in restoring division. In
[`Subtraction`](../../lib/nat128/nat128.agda) the input is a pair
of equal-width, big-endian buffers and an incoming borrow bit.
Process the least significant digit first and pass its borrow to
the remaining prefix.

## Arithmetic invariant

For two values `x` and `y` of width `n`, the output `z` and borrow
bits satisfy `outgoing * base^n + x = incoming + y + z`. The digit
case adds one base when the minuend is too small. Even the largest
digit plus one incoming borrow fits after this adjustment. The
buffer result preserves its original width, and `final-borrow`
shows that the outgoing bit is set exactly when `x < incoming + y`.

## Two callers

`order` proves that the lexicographic order of equal-width buffers
agrees with their numeric order. `sub-correct` proves the decoded
result of the public operation equals truncated natural subtraction.
For equal operands this operation returns zero immediately.

In division, equality also requires setting the quotient bit.
`division-step` combines the shift, comparison and subtraction for
one iteration. If the two buffers encode the current remainder and
a positive divisor, and the next prefix fits, the result agrees with
the [arithmetic scan](0770_nat128_division.md) extended by one bit.

## Writing a signed temporary

`ByteSubtraction.write-back` relates the arithmetic residue to the
[register mask](0797_nat128_bit_split.md) for any register whose
unsigned value differs from the mathematical subtraction by a multiple
of 256. The ordinary nonnegative case uses a multiple of zero.
`negative-write-back` specializes the proof to the representation
equation for a negative two's complement temporary. This equation
assumes that the register contains the subtraction result wrapped at
its bit width. The proof shows that masking still writes precisely
the low byte predicted by the borrow rule.

Agda 2.8.0 with `--double-check --ignore-interfaces` and agx check
the proofs, including the sixteen-byte specialization and a borrow
across a byte boundary. The model uses immutable results. Mutation,
aliasing, machine-level comparison and storage of quotient bits in
the implementation remain separate obligations.
