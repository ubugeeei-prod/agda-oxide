# Check projection eligibility for rewrite heads

A domain like `Subst A` in Abstract Binding Trees can name a function
returning a function type. Its application to all preceding parameters
alone does not make the enclosing definition projection-like.

Follow the head restriction in Agda 2.8.0
`Agda.TypeChecking.ProjectionLike.eligibleForProjectionLike`: retain
the guard for datatypes (including records) and postulates. Walk the
application from the last argument to avoid building an index list.

Agda with double checking and the new checker accept the abstract
reader regression. The existing indexed datatype rejection still passes.
The pinned rewriting/AbstractBindingTree module now passes the rule at
line 117 but still fails at line 124. No new path is counted.

See the [control measurements](../bench/history/2026_12_18_rewrite_candidates/README.md).
