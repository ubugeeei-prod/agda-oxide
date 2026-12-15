# Recognize forwarded operands in a homogeneous path image

[Decision 1343](1343_grouppath_lossy_profile.md) keeps the final
read-only comparison when solving two retained calls assigns an argument.
In Cubical, equality is defined by `_≡_ {A = A} = PathP (λ i → A)`.
A comparison can assign the carrier or endpoints and then unfold the same
arguments again under the interval binder. A diagnostic check of the
coherence square from `GroupPath` spent 93,521,468 of the default 100M
steps inside one such image comparison before exhausting the budget.

## Guard

Keep the solving trial and all of its rollback conditions. If it assigned
arguments, require lossy mode, no operand capture or rewriting, no new
metavariables, no additional pending equation and no nonvariant argument.
The existing checks on the function head and projection status still apply.

For each call independently, inspect its actual image. Require four
applications to the registered path type. Match its level and both
endpoints to the respective original operands by identity. Require an
explicit, relevant, unerased interval lambda whose body is a single
variable referring to the original carrier. Look up at most four
environment slots. An interval-dependent body, different endpoint or
unrecognized shape still requires the full image check. The guard
neither looks up a function by name nor retains any conversion state.

All four argument comparisons have succeeded in this trial. Under the
resulting solutions, applying the same path former to the same level,
pointwise constant family and endpoints respects those equalities.
[ForwardedPath](../../agda-oxide/semantics/core/unify/unify.agda) models this
congruence given the four equalities. The implementation establishes the
shape and identity premises separately. Native cases exercise scope,
changed endpoints and rollback of a provisional assignment.

## Evidence

[Measurements and remaining limits](../bench/history/2026_12_15_forwarded_paths/README.md)
cover complete modules, a reduced workload and the full GroupPath check.
A broader experiment recursively compared the spines of nested retained
calls during inspection. A changed composition then exceeded a 42-second
deadline. The selected guard has fixed inspection cost and leaves nested
calls alone. The cost of the complete coherence square remains open.
