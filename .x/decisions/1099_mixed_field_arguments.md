# Project mixed clauses after trailing arguments

A constructor can select a branch before the last ordinary argument
and interval have been supplied. The generated clause then binds
those arguments before its projection. Recognize this shape when
deferring a conversion that waits on the enclosing definition.
Keep the [existing obligation](1047_mixed_fields.md) to check every
such conversion after termination without solving any more holes.

In a projected call, match the record, field and full receiver arity.
Visit the path family, level, endpoints and coordinate as well as the
ordinary arguments. A field already proved terminating can be used
directly. When the sibling belongs to the current recursive component,
retain an edge to that field with its captures and remaining arguments.
Use this case only for a leaf sibling with trailing arguments and
simple variable or constructor inputs and local bindings. This keeps
unfolding from manufacturing evidence of structural descent. Fall
back to the ordinary call for other shapes.

The [replay](../bench/history/2026_12_13_finite_induction/README.md)
checks the original finite-set induction module. More general computed
arguments remain open. The tests are executable conformance checks.
