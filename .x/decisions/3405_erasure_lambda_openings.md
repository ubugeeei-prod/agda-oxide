# Reuse costly lambda openings within an erasure check

A shared lambda in an inferred solution can occur at different
expected types. Checking its quantity depends on the type and on
the use of the argument. Evaluating its body at a rigid variable
only depends on the closure, the variable level and the fixed store.

Keep up to eight openings per bucket in a table local to one
erasure check. Allocate the 256 buckets only after an opening costs
at least 256 steps. Require physical closure identity and the same
level. Bypass reuse during rewriting and operand capture. Charge a
step per hit and carry the depth bound into the enclosing check.
Always visit the opened value at the current type and position.

The regression checks hits, a colliding level and a fresh copy of the
closure in all four evaluator modes. Existing acceptance and rejection
tests exercise erased variables across shared branches. Equality's
`Erased/Level-2` still runs out of steps during conversion, so the
package count does not change.

See the [control measurements](../bench/history/2026_12_21_erasure_lambda_openings/README.md).
