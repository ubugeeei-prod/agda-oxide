# Recover an explicit predicate sort through an alias

Cubical Mini uses a partially applied correspondence family to write
the type of a predicate. A generalizable predicate at that type
stopped the warning check even after the carrier and both levels
had become explicit.

## Decision

When CantGeneralizeOverSorts is fatal, inspect a function application
to a generalized level, carrier and result level. Require that the
application reduces to an arrow with that same domain and that the
codomain under a fresh variable is the universe at that result level.
Do not assign a level in order to satisfy the warning check. Ordinary
declaration completion still checks the outstanding constraints.

## Evidence and limits

Agda 2.8.0 and the release checker accept the generalized predicate
identity, reject the carrier element as a proof and reject an unknown
variable type under -Werror. The [package checks](../bench/history/2026_12_19_cubical_mini_predicates/README.md)
cover predicates for Maybe. The analogous List correspondence gets
past its declaration but still stops at 107:26 on a run-time index
solution. Higher arities are outside this check.
