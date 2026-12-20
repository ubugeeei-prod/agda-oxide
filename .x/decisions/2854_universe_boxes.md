# 2854. Eliminate boxes in a partial universe

Follow the eliminated composition rule in Agda's
[doHCompUKanOp](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical/HCompU.hs#L54-L95).
In a composition whose type is itself a universe composition,
unglue the base and walls. On the inner face, fill up to the
current position and transport back along the reversed type line.
Combine both systems before composing in the base type.

Permit head transport from a box or on a literal extent for a
closed nullary data type. The same restriction permits an empty
outer extent after a Glue transport on a literal with a point
source. Keep the checks for exactly one total endpoint.
KleinBottle.Properties now needs the dependent split of a section
over a circle box. The companion test export also needed a shorter
comment to keep eval.ml within the 666-line limit in CI. See the
[measurements](../bench/history/2026_12_20_cubical_universe_boxes/README.md).
