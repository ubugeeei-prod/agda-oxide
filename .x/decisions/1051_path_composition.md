# Compute homogeneous composition at a path point

In Homotopy.Loopspace, comparing the walls of two compositions on
their common face alone still failed at line 294. Opening the two
functions at a fresh point handled the reflexive case, but syllepsis
at line 317 also observes a composition through path application.

Use the pointwise rule from Agda's `doPathPKanOp` in
`src/full/Agda/TypeChecking/Primitive/Cubical.hs` at 3d04bacc.
Keep the saturated composition until applied. At a point j use
the family at j, retain the original wall at j and add the constant
endpoint walls on ~ j and j. Apply the base path at j as well.
Use the registered path eliminator and partial union. Leave the
operation stuck if either primitive is unavailable.

The splitting argument at line 510 also requires inferring a path
from its value at a reversed coordinate. Keep the endpoints of
a neutral path during eta comparison. Invert just the newest
variable when the other arguments are earlier variables. Check
both endpoints and replay the equation without solving before
committing the assignment. Skip this inversion during operand
capture and rewriting.

Finally retry postponed equations before refining a flexible
result of a path application to a function. A previous constraint
can already determine the remaining path type in slideSquare.

The [comparison](../bench/history/2026_12_13_loopspace/README.md)
covers the two new roots and counterexamples. Dependent transport
of paths and general inversion of interval expressions remain
outside this change.
