# Ruling out an incompatible local functor

In agda-prelude's Tactic.Reflection.Parse, mapping a fold over a
traversal requires a functor for StateT. The candidate from a local
Traversable parameter is for a rigid variable F. The trial needs
`?M xs i = F i` at a fresh index, while a pending equation in the
original context requires `?M xs a = StateT … a`. Substituting the
outer variable a for i would equate two distinct rigid heads.

Apply the existing family incompatibility check in this direction too.
Require the same metavariable, matching outer variables, a fresh trial
index, an unguarded equation at the original depth and a defined
datatype. Preserve the existing exclusions for rewriting and capture.
Ordinary instance search must still solve the remaining constraints.
Keep overlap classification with the candidate definition.

Four probes agree between Agda 2.8.0 with double checking and all four
release modes. The unique box functor works. A changed result type,
two competing box instances and an underconstrained traversal fail.
The instances, metas, level differential, expression and unification
suites passed 703 cases.

See the [control measurements](../bench/history/2026_12_18_local_functor/README.md).
