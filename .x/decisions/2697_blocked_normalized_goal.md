# 2697. Retry a tactic that blocks on its inferred goal

Inside nested binding syntax the final macro can run before the
application learns its result. An eager tactic may reject the open
goal, while a different tactic explicitly waits for that metavariable.
Delaying both changes acceptance.

Recognize a direct macro without arguments that enables normalization,
binds the inferred type of its own hole and immediately requests
`blockTC (blockerMeta m)` on that goal. Require the original arity of
the pending type and no projection. Follow at most eight initial
binds, without executing effects or following other actions. Reuse
the typed hole and the existing delayed expression check. Keep an
unsolved goal pending until settlement reports it. General blockers,
compound actions and speculative invocations remain unsupported.

Agda 2.8.0 and the checker accept the waiting proof and reject both an
unequal endpoint and a tactic that does not wait. In the last case the
checker still reports unsupported inspection of the open type.
Numeric.Rational passes the addition proof. The multiplication proof
needs reordered context domains. See the [control](../bench/history/2026_12_19_blocked_normalized_goal/README.md).
