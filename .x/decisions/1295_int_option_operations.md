# Prove the operations of Int_option

[`int_option.agda`](../../lib/int_option/int_option.agda) proved that
decoding inverts encoding, but none of the operations in
[`int_option.mli`](../../lib/int_option/int_option.mli) had a model:
`of_int`, `is_none`, `matches` and `get`. The incremental engine relies on
these operations to look up optional identities.

## Model integers as offsets below the reserved maximum

An integer is modeled by its offset from `min_int`, so `max_int` is offset
`n` and every integer is at most `n`. A present `Index n` is below `n`.
`is-none` and `matches` are `Int.equal`, which is `_==_` here. `get` returns
`nothing` where `int_option.ml` raises `Invalid_argument`.

* `ordinal-below`: a present value is never the reserved maximum, so
  `some (get x)` is never `none`.
* `is-none-absent`, `is-none-present`: `is_none` holds exactly for the
  maximum.
* `get-present`, `get-absent`: `get` returns a present integer unchanged
  and refuses the absent one.
* `matches-self`, `matches-absent`, `matches-exact`: an entry matches the
  value it stores, the sentinel matches no value, and a match identifies
  the entry.
* `encode-decode`: `of_int` loses no integer. Every integer up to the
  maximum is the encoding of its decoding.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (40 definitions) and rejected a
mutation in which `get` returns the sentinel. A new case in
`int_option_test.ml` checks `matches` on every pair of six boundary
integers, including `min_int` and `max_int`.

These are specification proofs about a model and an executable conformance
case, not a proof that the native code refines the model. Two's-complement
wrap-around is outside the model because no operation does arithmetic.
