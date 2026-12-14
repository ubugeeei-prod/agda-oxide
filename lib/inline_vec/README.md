# Inline vectors

`Inline_vec` carries fixed-length vectors of non-float values through unboxed
records. Zero to two elements fit in nullable inline fields. Three or more
elements share a pointer to an owned immutable array. Use `of_array` to capture
a shallow snapshot of mutable input.

Construction through `empty`, `singleton`, and `pair` and access through
`length` and `get` have checked allocation-free contracts. The kind tracks
the modes of the element type, so vectors of immutable values can cross
domains. The non-float kind keeps immutable-array reads free of float boxing.
Indexed access returns `Null` for invalid positions.

An enclosing record stores three fields for each vector. Compare the full
record size and its workload's length distribution before replacing a
single array reference with a vector.

The [Agda model](inline_vec.agda) proves sequence order, length, lookup, and
out-of-range results. It also models the three nullable fields: every vector
the interface builds satisfies one invariant, is the canonical vector of its
elements, and answers `length` and `get` as its sequence does. The array
bound check is exactly what keeps `Iarray.unsafe_get` in bounds.
The [native tests](inline_vec_test.ml) also exercise input
mutation, portable access, and allocation.
