# 1067. Check partially applied families and mixed projections

## Decision

For a blocked comparison of two prefixes of the same family, compare
them at a fresh rigid argument if every inverse clause needs more
arguments and the next domain is an ordinary relevant function domain.
This exposes the heads used by the existing inversion check. The same
prefix alone gives no evidence that an index can be recovered. Keep the
rewrite and inversion depth guards.

In mixed projection and ordinary clauses, let a constructor select the
outer branch. Keep trailing variables, wildcards and dot patterns with
each field when the remaining whole-value clauses are disjoint. A later
equality proof can force the dot pattern for one field only. Reject
binders that could shadow a prefix variable or capture a dot expression.
The spelling check is conservative for names with distinct scopes.

For an unnamed implicit argument to a local variable, preserve its
visibility in the guarded function constraint. Other constraints must
still settle the unknown type. In a reasoning chain with a prepared
prefix, check the suffix first only for a bare polymorphic step. A
broader reordering broke MGS.Universe-Lifting in TypeTopology.

For missing cases, follow a written interval variable or wildcard only
when the declaration already has a path at this position. Respect the
absurd-clause option and require evidence of emptiness. The first
remaining row supplies the pattern evidence. Some reversed orders with
a right-hand lambda still fail even though Agda accepts them.

## Evidence

Agda 2.8.0 with --double-check and agx accepted the unmodified modules
foundation-core.truncated-types, foundation.dependent-products-propositions,
foundation.equality-dependent-function-types and UF.Equiv-FunExt.
The regression tests cover wrong indices, unsolved arguments, binder
capture, overlapping clauses and nonempty missing cases.
See the [Cubical checks and timing control](../bench/history/2026_12_13_truncated_types/README.md).
