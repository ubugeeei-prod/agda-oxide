# Model the inline vector's nullable fields

[`inline_vec.agda`](../../lib/inline_vec/inline_vec.agda) modeled a vector
as a four-case sequence type. The record
[`inline_vec.ml`](../../lib/inline_vec/inline_vec.ml) actually stores,
`#{ first; second; many }`, was not modeled. Neither were the order in
which `length` reads its fields or the bound check before
`Iarray.unsafe_get`.

## Follow the record field by field

`Repr` has the three fields, with `nothing` for `Null` and a list for the
immutable array. `empty-repr`, `singleton`, `pair`, `of-array`,
`repr-length` and `repr-get` follow the OCaml clauses. `repr-length` reads
`many`, then `second`, then `first`. `repr-get` refuses a negative index,
compares a wide index with the array length, and otherwise selects a field.

* `in-bounds`: below the array length an element is present, so the
  unchecked read stays in bounds.
* `checked-at`: the guarded read equals the plain lookup.
* `Valid`, `of-array-valid`: every vector `of_array` builds satisfies one
  invariant. A wide vector holds at least three elements and nothing
  inline. An inline vector fills its fields starting with `first`.
* `canonical`: a valid vector is the vector `of_array` builds from its
  elements, so each sequence has exactly one representation.
* `empty-elements`, `singleton-elements`, `pair-elements`: the
  constructors build the canonical vectors.
* `valid-length`, `valid-get`, `of-array-length`, `of-array-get`,
  `of-array-past-end`, `of-array-negative`: the `.mli` contracts of
  `length` and `get` hold for every built vector.
* `gap-length`, `gap-get`: the invariant is needed. Without it `length`
  counts a `second` field that `get` cannot reach at position 0. The
  abstract type keeps such records out of reach.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (63 definitions). ag2o rejected two
mutations: `length` returning 1 for two inline elements, and a bound check
one element too wide.
A new case in `inline_vec_test.ml` compares each constructor with
`of_array` on length and on positions -1 to 3.

These are specification proofs about a model and an executable conformance
case. They do not establish that the compiled record refines the model.
The allocation contracts are checked by `[@zero_alloc]` and the allocation
test, not by the model.
