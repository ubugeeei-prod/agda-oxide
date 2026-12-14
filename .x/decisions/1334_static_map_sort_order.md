# Prove Static_map's duplicate check independent of input order

[`1300`](1300_static_map_admission.md) proved the adjacent duplicate scan
exact over a sorted list, but it did not relate that list to the input.
`build` in [`static_map.ml`](../../lib/static_map/static_map.ml) sorts a
copy of the input with `Array.sort` and `String.compare`. The model uses
the sort's contract, a sorted permutation of its input. It does not model
the standard library's algorithm.

* `Perm`, `perm-sym`: permutations by skipping, swapping adjacent keys and
  chaining.
* `occurrences-perm`: a permutation keeps how often each key occurs.
* `distinct-once`, `once-distinct`: keys are distinct exactly when each
  occurs at most once.
* `distinct-perm`: so distinctness survives any permutation.
* `admit-input-complete`, `admit-input-sound`: for a sorted permutation of
  the input, `build` admits exactly the inputs within the limits whose keys
  are distinct, whatever their order. The sort only lets the scan see
  duplicates side by side.

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (405 definitions). ag2o rejected a
mutation that no longer counts an occurrence. A new case in
`static_map_test.ml` builds every order of four distinct keys, which are
admitted, and the same orders after a duplicate, which are refused with
`Duplicate`.
