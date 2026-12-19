# 2758. Preserve private blocks inside opaque instances

Cat.Morphism.Instances puts the helper for a successor h-level
inside an opaque private block. Recognize the same signatures, clauses
and four overlap pragmas within that private block as directly inside
the opaque block. Leave the parsed nesting intact. The existing
declaration traversal owns registration, visibility and sealing.
Keep unfolding directives at the opaque level.

Agda 2.8.0 and the checker select the private witness and reject
equating its value with the sealed implementation. The registration
tests cover all four pragmas with and without the private block and
keep refusing INLINE here. See the [package control](../bench/history/2026_12_19_cubical_mini_morphism_instances/README.md).
