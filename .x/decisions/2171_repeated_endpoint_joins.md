# Transport along paths with repeated endpoint faces

In Cubical `Categories.RezkCompletion.Construction`, the identity proof
on line 296 transports along the diagonal of a square. Its extent is
`i ∨ (~ i ∨ (i ∨ ~ i))`. Repeating an endpoint leaves the same two faces
as `~ i ∨ i`. The uniform extent is empty. The join does not reduce to
`i1` at an interior point.

Reuse the [three-edge transport](0871_universe_transport.md) when every
leaf of a join is the fresh coordinate or its complement and both appear.
Carry a two-bit mask and one shared allowance down the tree. Charge each
join, recognize at most 31, and return false on an unexpected leaf or
exhaustion of this local allowance. This bounds visits even when both
children share a subtree. The same test serves Glue.

The middle line can itself be a [path composition](1051_path_composition.md)
applied at the fresh coordinate. Keep ordinary applications under their
eliminator. During zero-extent transport with `TRANSPPROOF`, allow the
registered path eliminator to observe a saturated composition there.
The pointwise rule exposes another universe composition whose walls
still require both endpoints. Retain the usual depth check and skip
this demand during operand capture and rewriting.

The [measurements](../bench/history/2026_12_16_repeated_endpoint_joins/README.md)
cover separate witnesses, wrong middle paths and the original prefix
through `RezkId`. The full module now runs longer and reaches the resource
limit. The remaining cost after this definition needs investigation.
