# Prove Nat128 addition and digit parsing against checked arithmetic

[`nat128.agda`](../../lib/nat128/nat128.agda) proved the restoring
division, the doubling pass inside it, subtraction, comparison and
saturating `sub`. `Nat128.add`, `multiply_add` with a general radix and
`of_digits` had native tests only.

## Model the carry pass like subtraction

`Addition` is parameterized by the base, as `Subtraction` is. Its
`add-digit` mirrors one iteration of the loop in
[`nat128.ml`](../../lib/nat128/nat128.ml): the temporary is the
incoming carry plus both digits, and the pass subtracts one base
exactly when the temporary does not fit a digit. `add` walks the
buffers from the least significant digit and returns the `Pass` record
that `Limbs` already uses for the doubling pass. The balance equation
of each step is `Subtraction.propagate` with the roles of the two
sides swapped, so the proof reuses it unchanged.

* `Addition.carry-bound`: the temporary is below two bases, so the
  outgoing carry is a single bit.
* `Addition.add-correct`: `result (add xs ys false)` equals
  `checked (limit n) (decode xs + decode ys)` for every base and width.
  The output encodes the exact sum below the capacity, and the final
  carry reports overflow exactly.
* `ByteAddition.word` instantiates the pass at sixteen bytes and base 256.
* `ByteAddition.temporary` bounds each temporary by 511.
* `ByteAddition.write-back`: in any register holding the temporary,
  `v land 255` and `v lsr 8` are the digit and carry of `add-digit`.

## Model multiply_add with a natural carry

`of_digits` calls `multiply_add out radix n` once per digit and fails
when the returned carry is not zero. `Scaling` models it for any
positive base with a natural-number carry. `quot` divides each
temporary by the base by repeated subtraction, with the temporary as
fuel. Agda's `Nat` division builtins have no lemmas in scope.

* `Scaling.scale` keeps `decode xs * r + c ≡ carry * limit n + decode
  output` for every radix and incoming value.
* `Scaling.fits-checked`: a zero carry occurs exactly when the result
  fits, and then the output holds it.
* `Scaling.of-digits-correct`: the digit loop of `of_digits` returns
  `checked (limit n) (horner r acc ds)` for every positive radix. A
  positive radix never shrinks the accumulator, so the early `None`
  after a prefix overflow is the overflow of the whole numeral.
* `ByteScaling.word` instantiates `scale` at sixteen bytes. `two-bytes`
  and `one-byte` evaluate decimal 256 in two bytes and in one byte.

## Keep closed values below 2^128

The repository's own checker, which CI runs over every specification,
represents `Nat` literals as `Nat128` and reports a resource error for
a closed value of 2^128 or more. The first version stated the byte
instances as `checked (limit 16) …`. ag2o evaluated `limit 16` and
stopped with "literal is outside the supported range". The instances
now return the `Pass` and `Scaled` records, which mention the limit
only inside the conservation equation. The general theorems still give
checked arithmetic below 2^128 for those records. Agda 2.8.0 checks
both versions.

## Evidence

Agda 2.8.0 checks `nat128.agda` with `--safe --without-K
--double-check`, and ag2o checks it with `--safe` in each evaluation mode. A [native test](../../lib/nat128/nat128_test.ml)
runs the `ByteAddition.across` example, 255 + 1 = 256, against the
compiled code beside the existing all-bytes carry cases. It also parses
hexadecimal `1` followed by 15, 31, 32 and 33 zeroes. Only the last
two exceed 2^128 and return `None`.

This is a specification proof over a model, not a refinement: buffers
are lists of bounded digits rather than the `Bytes` value updated in
place. Character decoding, underscores and the radix range of
`of_digits` are outside the model, as is the bound that keeps the
`multiply_add` carry below the radix. `mul` and `to_string` remain
without a model.
