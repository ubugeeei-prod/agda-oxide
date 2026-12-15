# Project a stuck computation at an eta record index

LibNonEmpty uses equality to determine fields of a pair produced by a
stuck fold. When one index is an ordinary eta constructor with a
complete spine of flexible variables and the other is blocked on a
rigid value, compare the constructor against the projections of that
value. Check the expected datatype and skip erased and irrelevant
projections. Use the existing dependent field comparison, occurs check
and restrictions on eliminating reflexive equations without K.

The [dependent pair specification](../../agda-oxide/semantics/elab/constraints/indices.agda)
proves both round trips between equality of pairs and equality of
their fields with transport. This proves the mathematical decomposition.
The implementation guards are covered by executable controls. Agda
2.8.0 and agx agree on both orientations, a wrong result projection,
a no-eta record, a shared field and a cyclic solution. Both accept the
original LibNonEmpty. See [measurements](../bench/history/2026_12_13_type_theories/README.md).
