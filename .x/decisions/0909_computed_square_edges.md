# Admit homogeneous squares with computed edges

In Cubical f92da774, HITs.SetTruncation.Properties defines δ between
an earlier path constructor and the action of a point constructor on
a path. Both edges have the same point endpoints. Requiring the edges
themselves to be fields excluded this constructor.

Check the signature first, then open the outer family at a fresh
interval. For a homogeneous square, the two outer boundaries already
undergo the positivity scan. Restrict the inner corners to fields or
fully applied points of this datatype with only fields as arguments.
This keeps other recursive expressions out of the family. Check the
final target and its parameters as for a line. Deeper towers still
require field boundaries. See the [corner proof](0906_square_edge_endpoints.md).

Agda 2.8.0 with double checking and agx compute all four sides of
[the reduced example](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml).
Both reject reversing the path and confusing the two edges at a
generic point. In the first case agx reports an unsupported constructor
where Agda reports unequal terms. Both accept the same earlier edge
on both sides.

Rename the first 106 lines of the upstream file to ObserveDelta.
Agda under the library flags and all four agx evaluators accept the
12 definitions. The complete file next needs a split at line 118.
[Control measurements](../bench/history/2026_12_13_computed_square_edges/README.md).
