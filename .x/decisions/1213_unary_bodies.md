# Supply the input to closed unary definitions

The checked tree for `main = pow 2` has a body and no binding node.
Previously, invoking it with one runtime operand reached the end of
the tree with one operand still pending.

First check the global signature, explicit natural arguments and result,
function kind and active rewrite rules with `Scalar.natural_function`.
For a unary top-level body, turn an explicit lambda into a binding
and its body. For a constructor, definition or application, introduce
a binding and apply the closed term to slot zero. A global body at this
point has no outer variables to shift. Leave other trees unchanged.
Use this view for ordinary calls, recursive discovery and loop setup.
The existing traversal charges the same visits as the expanded program
and checks arithmetic and saturation after the final operand arrives.

[Measurements and differential checks](../bench/history/2026_12_14_unary_bodies/README.md)
cover both native backends. Portable tests include a partial subtraction
to detect reversed operands. Postulates and self aliases remain unsupported.
A partially bound multi-argument tree would require tracking its environment
before inserting any further binders. That extension remains open.
