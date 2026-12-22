# Retain a local call at a fresh constructor index

In the emptiness check for `X` in TypeTopology's
`Ordinals/Exponentiation/Taboos.lagda`, the first equality index sets
the constructor's only fresh field to `f (inr ⋆)`. Quoting its blocked
transport normalized enough of the ordinal proofs to exhaust the
remaining steps before comparing the second index.

In ordinary lossy checking, retain a local call blocked on such an
injection only at the first equation. Require a single fresh field,
an unchanged prefix of relevant variables, a closed constructor argument
and no partial refinement. Check dependencies through variable types.
The field was just introduced, so older entries cannot mention it.
Bind it without refreshing those entries. Later equations still compare
the actual values. Render the short call in a stuck comparison. Leave
erasure, sized types, faces, rewriting and operand capture on their
existing paths.

Agda 2.8.0 with `--double-check` and the release checker accepted the
variable refinement and rejected both a stuck constructor and reflexive
elimination without K. The pinned reference check reaches a later
instance search and still exhausts the budget. Coverage is unchanged.

See the [control measurements](../bench/history/2026_12_22_fresh_injection_indices/README.md).
