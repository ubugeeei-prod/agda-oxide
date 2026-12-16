# 2205. Check local module arguments and partial elements at their use sites

Agda 2.8.0 warns that a module placed in an opaque block stays transparent.
Reset sealing at the module boundary, including a module in a where clause.
Retain sealing for the enclosing declarations and for explicit inner blocks.
A local module telescope can learn an omitted index from the application
in the enclosing clause. The clause must still account for every unsolved
metavariable, including those of unused helpers.

For an inferred partial element with a known carrier, specialize the
solution and the expected type on the same face. Preserve the general
comparison for a sort or an unknown family. Restricting an inferred sort
too soon left a level unsolved in the higher inductive filler test.
When ordinary conversion fails under function binders, compare the
domains again and use the existing typed spine comparison on the result.
Check the binder visibility, relevance and erasure before descending.
Charge work and depth for each binder.

[Measurements and controls](../bench/history/2026_12_16_local_partial_elements/README.md)
cover both orientations and the earlier package roots. In Cubical Mini,
Foundations/Univalence now reaches the use of the fibre extension in
unglue-is-equiv. Its inferred boundary still fails to compare with the
partial argument. The file stays uncounted.
