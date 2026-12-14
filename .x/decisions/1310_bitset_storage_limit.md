# Prove the storage-limit check of Bitset.create exact

[`bitset.mli`](../../lib/bitset/bitset.mli) documents that `create` raises
`Invalid_argument` when the storage would exceed the runtime's byte
sequence limit. [`bitset.ml`](../../lib/bitset/bitset.ml) refuses when
`words > Sys.max_string_length / 8` and otherwise allocates `words * 8`
bytes. [`1303`](1303_bitset_word_count_and_scan.md) left this check
unmodeled.

## Model

The limit is written as `q * 8 + r` with `r < 8`, the result of dividing
by 8.

* `storage-fits`: every accepted size fits. `words ≤ q` gives
  `words * 8 ≤ q * 8 + r`, so the allocation never exceeds the limit.
* `storage-exceeds`: every refused size would exceed it. `q < words` gives
  `q * 8 + r < words * 8`.
* `max-string-length-split`: on 64-bit hosts the limit, 2^57 - 9, is
  `18014398509481982 * 8 + 7`, by evaluation.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (89 definitions). ag2o rejected a
mutation that weakens the remainder bound to `r < 9`. A new case in
`bitset_test.ml` checks, on the host, that `max_string_length / 8` words fit
and that one more word does not. It requires `create` to refuse the
capacity that needs one word past the limit, which happens before any
allocation.

These are specification proofs about natural-number arithmetic and an
executable conformance case. Machine-integer overflow in
`((capacity - 1) lsr 6) + 1` is outside the model.
