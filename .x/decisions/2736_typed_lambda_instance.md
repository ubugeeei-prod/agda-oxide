# 2736. Typed lambdas as instance indices

A cubical lambda with a typed explicit binder must be a function.
Waiting to distinguish it from a path can leave the entire carrier
of an instance unconstrained. A recursive function instance may then
specialize its own argument indefinitely until the search budget ends.

When the expected type is an open metavariable with application
eliminations and is a direct argument of a pending class goal,
check the annotated binder and body first. Preserve postponement for
unannotated binders, patterns and projections. Neither the overlap
rules nor the depth budget changes.

Agda 2.8.0 and the release select the function method over the general
method and reject the opposite endpoint. The Cubical Mini vector
predicate advances to the separate local helper at line 32. See the
[control](../bench/history/2026_12_19_typed_lambda_instance/README.md).
