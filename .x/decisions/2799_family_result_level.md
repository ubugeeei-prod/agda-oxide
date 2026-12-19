# Infer a family result level after resolving applications

When an application of a generalized family `Q : A → Set p` waits
for `Q` to become rigid, its result sort can still determine the hidden
level `Q.p`. Inspect one codomain at a fresh variable when partitioning
the constrained variables. Leave the direct outer level available for
the existing equation retry. Keep the full outer spine requirement.

Agda 2.8.0 with double checking and the native regression accept
the dependent composition and reject an explicitly bound family
at a different module level. The pinned Equality check advances
from line 1566 of `Modality.Basics` to the incomplete opaque
signature at line 2262. No module credit is claimed.

A separate probe with the distinct module level replaced by a
generalizable variable was accepted by both native builds and rejected
by Agda. Investigate specialization of written levels separately.
The controls compare the change in isolation on `27ce491cd`.

See the [control measurements](../bench/history/2026_12_19_family_result_level/README.md).
