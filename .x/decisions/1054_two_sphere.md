# Transport paths in the two-sphere proof

In HITs.S2.Properties the reflexive case of sym≡cong-sym compares
a transported cube with a reversed path. Treating the transport
as opaque failed at line 122.

Use the transport clause of Agda's `doPathPKanOp` in
`src/full/Agda/TypeChecking/Primitive/Cubical.hs` at 3d04bacc.
Wait for a point j. At that point compose in the underlying line
of types. Apply the source path at j for the base and the original
transport face. On the two additional faces use the varying endpoint
lines at the composition coordinate. Require the registered path
eliminator, partial union and homogeneous composition with matching
interval operations. Compare the path types before applying eta
against a checked function.

The local cube cc still had open edges at line 100. Its six inferred
squares constrain paths at two consecutive fresh points. When checking
a square on the inner face, the edge is applied to the outer point.
Allow that earlier point for a constructor result. The existing
pattern assignment checks the scope of constructor fields and requires
all parameters to precede the point. Both endpoint checks must finish
in the same trial. Reversed coordinates retain the stricter rule in
[decision 1051](1051_path_composition.md).

The [tests and measurements](../bench/history/2026_12_13_two_sphere/README.md)
include a changed path with identical endpoints and a wrong vertex.
Comparing two images of different compositions under a split in
HITs.Wedge.Properties remains open.
