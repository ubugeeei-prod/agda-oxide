# Wait for the carrier of a record pattern in a motive

In `subst (λ (mk b) → P b) (wrap eq)`, the second operand determines
the record type. Inferring an arbitrary record from the constructor
alone would be wrong. A record can permit pattern matching without
having eta, and a term without enough information must stay unsolved.

Use the existing delayed lambda obligation when the explicit domain is
still flexible and the codomain of the function is a sort. Retry after
the equality can constrain the domain. Keep the existing checks for
the pattern directive, the motive body and unresolved goals. Leave
ordinary value-producing lambdas on their previous path.

Agda 2.8 and the changed checker accept the reduced substitution.
Both reject removing the pattern directive, substituting a constant
index and leaving a hole. The previous checker rejected the valid
pattern. Equality's `Erased/Level-1` advances from 1364:27 to the
generalized equality argument at 1429:5. No new path is counted.

See the [control measurements](../bench/history/2026_12_21_record_motive_domain/README.md).
