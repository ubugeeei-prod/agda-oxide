# Reduce partial definitions in inferred runtime functions

A runtime function inferred from an erased proof can mention erased
locals in a partial application such as `pass {A}`. Applying the
function to one fresh variable exposes the identity body. The erased
type parameter is absent from this body.

On an erased-variable failure, try one extra argument under at most
eight existing lambdas. Restrict this recovery to a completed function
definition and an unfrozen, unretained solution applied to the entire
original context. Skip speculative solving, operand capture and
rewriting. Read back the body with the ordinary scope and occurs checks.
Require a successful quantity check and conversion to the original
solution before installing the new lambda. The unchanged partial
application does not become a runtime value.

Agda 2.8 accepts the identity example but leaves unsolved goals for
both an opaque function and a body that still returns an erased local.
The tests exercise all three outcomes. Equality's `Equivalence/Erased`
advances from 343:3 to an erased record field at 620:18.

See the [control measurements](../bench/history/2026_12_21_erased_partial_solution/README.md).
