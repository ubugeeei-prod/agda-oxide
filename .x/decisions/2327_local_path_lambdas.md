# Check a local path lambda against its use

In Cubical IntegerMatrix.Elementaries the local inverse applies a path of
functions to a coordinate and then applies the result. Eager inference
assigned an ordinary interval function before the consuming expression
could constrain the endpoints. Agda 2.8.0 accepts the original module.

In full Cubical mode, reuse the deferred checking path for a signatureless
let with a single untyped explicit binder used as a non-final argument
in an application. Peel outer parentheses and charge the traversal to
the existing budget. The syntax only selects when to check. The ordinary
checker still requires a type, verifies the body and checks both endpoints.
Preserve the existing behavior for where declarations and typed binders.

The source tests include a valid path, reversed endpoints, an explicit
interval annotation, an ordinary function and an underconstrained use.
Agda and all four evaluator modes agree on acceptance in standalone probes.
[Package evidence](../bench/history/2026_12_17_local_path_lambdas/README.md)
covers Elementaries and Diagonalization. A separate multi-pattern extended
lambda in Smith.NormalForm still fails. Broader postponement would need
evidence for let bindings that have no constraining use.
