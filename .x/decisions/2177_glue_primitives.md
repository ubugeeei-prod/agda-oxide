# Check externally declared Glue operations

Agda permits a library to declare `primGlue`, `prim^glue` and
`prim^unglue`. The expected types follow the pinned Agda implementation
in `src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs`. Use the
operations in the current module's import view. Compare all binder
visibilities, the face, the universe levels, the map from each partial
carrier to the base, and both value types. Publish all three bindings
for duplicate detection in either import order. The reserved module
still requires the exact embedded source.

The evaluator projects the center of a contractible fiber. Kitcat uses
a custom record for this contraction. Check the Sigma pair, forward
map, witness record, and both contraction fields at rigid arguments.
Check the orientation and endpoints of both paths. Require relevant,
non-erased projections. Keep the contraction's center separate from
the first projection of the Sigma fiber, including during conversion
of projected systems.

For the empty face, compare the actual subtype projection of the
bound extension with that center on an arbitrary neutral equivalence.
An opaque witness can have the right signature and fail this check.
Report unsupported evidence in this case. The uniform-face reduction
also relies on how the extension computes on an open interval. Keep
that optimization for the embedded operation until the additional
equation can be checked.

The `EmptyFace` specification in `intrinsic_bindings.agda` proves the
selected point has the required image and agrees with projection
from the extension under the empty-face equation. The executable
tests cover the implementation separately.

[Verification and costs](../bench/history/2026_12_16_glue_primitives/README.md)
