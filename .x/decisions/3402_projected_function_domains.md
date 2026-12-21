# Retry projected families underneath function types

A section argument can occur in a relation underneath a function
binder. A second pattern lambda then needs the domain of that
function before it can match a record. The postponed equation has
a Pi on one side, so the final retry did not supply projection
information to the existing traversal.

Pass the same projection lookup to the retry at a Pi as at an
applied type constructor. Use the existing domain and codomain
traversal with a fresh slot under the binder. The ordinary scope,
relevance, saturation and conversion checks still apply.

The reduced example uses two implicit function extensionality
proofs and nested patterns on a non-eta record. Agda 2.8 and the
changed checker accept it and reject a reversed proof or a hole.
The previous checker could not determine the second domain.
The pinned `Erased/Level-2` check still reaches the step limit,
so no package path is recorded.

See the [control measurements](../bench/history/2026_12_21_projected_function_domains/README.md).
