# Unsigned 128-bit arithmetic

[`Nat128`](nat128.mli) stores a value as 16 big-endian bytes.
Addition and multiplication return `None` on overflow. Subtraction
saturates at zero. `div_mod` returns `None` exactly for a zero divisor.

## The shift inside division

[`div_mod`](nat128.ml) consumes input bits from most to least significant.
For each bit it doubles the remainder and adds the bit. This inner pass
starts at the least significant byte so each carry reaches the next
higher byte. For example, shifting `00 FF` and appending one gives
`01 FF`. The low byte stores 255 and passes one to the high byte.

[`nat128.agda`](nat128.agda) checks the following properties.

* `Division.correct` establishes the quotient and remainder equation,
  the strict remainder bound and the width bound on the quotient.
* `Bytes.byte-equation` accounts for the outgoing bit and low byte in
  one iteration. `Bytes.intermediate` bounds the temporary by 511.
* `Register.append-bit` proves that masking the temporary with 255 and
  shifting it right by eight give that same byte and carry bit. This
  holds in any register of at least nine bits with zero extension.
* `Register.input-bit` identifies the bit extracted by a shift and a
  mask of one. `Register.consume-byte` proves that reading positions
  seven down to zero extends the dividend prefix by exactly one byte.
* `Limbs.checked-pass` proves that the carry reports overflow exactly.
  `Limbs.division-pass` proves the carry can be ignored when the buffer
  holds the current remainder and can fit the next input prefix.
* `Addition.add-correct` proves that the right-to-left addition pass
  returns `checked (limit n) (x + y)`: the exact sum below the
  capacity and `nothing` exactly on overflow, for any base and width.
  `ByteAddition.temporary` bounds each temporary by 511, so the carry
  `v lsr 8` is a single bit, and `ByteAddition.write-back` identifies
  `v land 255` and `v lsr 8` with the modelled digit and carry.
* `Scaling.fits-checked` proves that `multiply_add` with any radix and
  incoming digit returns `carry = 0` exactly when the product and digit
  fit the buffer, which then holds them. `Scaling.of-digits-correct`
  proves that the digit loop of `of_digits` agrees with checked Horner
  evaluation: a carry out of any prefix means the whole numeral is at
  least the capacity. Character decoding, underscores and the radix
  range check are not modelled.

The specification models fixed-width registers with Boolean bits and
buffers with bounded digits. The [native tests](nat128_test.ml)
exercise the concrete byte operations, including carry and borrow
across the whole word. Connecting the register model to compiled
machine operations and proving the in-place updates remain open.
