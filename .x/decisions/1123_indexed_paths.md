# Refine the indices of higher inductive constructors

The free category of a graph and the free category of a quiver
both index expressions by their source and target. The unit and
associativity paths preserve these objects. The set truncation
constructor adds two interval coordinates in the same fiber.

In full cubical mode, put the earlier constructors in scope while
checking indexed signatures too. Open every path at a fresh point.
Require every index of the final carrier to be a bare field bound
before any of those points. The declared parameters must still
convert and the ordinary endpoint, universe and positivity checks
still apply. The arguments of PathP cannot mark fields as determined
by the indices of the datatype.

When splitting a scrutinee, open each constructor with the datatype
parameters alone. Unify the resulting indices against the scrutinee's
indices with the ordinary dependent telescope solver. Refresh the
whole constructor application in the refined context, including
its path eliminations. A blocked equation still blocks the split.
In particular a diagonal point forces the two outer objects to
agree, while a path with two fresh objects preserves their order.

Agda 2.8.0 and Ag2O check the copy example in
[the datatype tests](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml).
Both reject a wrong diagonal, transposed indices and a constant
branch at either end. Agda also checks the moving-index control.
Ag2O leaves it unsupported until the split can transport along the
index path. The ordinary higher inductive restrictions on index
inversion and emptiness remain in force.

See [the two free categories](../bench/history/2026_12_13_free_categories/README.md)
for the original sources and a cost comparison.
