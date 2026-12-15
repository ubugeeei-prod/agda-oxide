# Name the parameters of a homogeneous identity family

Read the shared level, carrier and point of the family and its reflexivity
constructor one binder at a time. Require a relevant, unerased binder each
time. Then check the second endpoint and universe of the family separately
from the constructor's result. Matching a definition at the head of
Term.spine4 enforces an exact global call with the arguments ℓ, A, x, x.

Keep both global lookups eager. Changing an invalid constructor index into
a mismatch would hide a broken store. The predicate has no reduction or
step charge. Existing transport guards still require a single constructor,
an unsealed family and the correct parameter and index counts.

A portable native caller compared the old and new predicates on 387
inputs with zero steps. These vary each binder's domain, erasure,
relevance and visibility, telescope length, result universe, head and
arity, and all 256 four-variable argument sequences over indices 0 to 3.
An unknown constructor still raised the store error on a malformed family.

The 31 term and 140 evaluator test traces matched. All 252 unification and
14 indexed transport tests passed. The CLI returned identical diagnostics
and statuses on the eight transported identity examples in each of the
four modes. The existing cast specification passed upstream safe double
checking and all four modes.

The [native comparison](../bench/history/2026_12_15_identity_family/README.md)
found a saving of 168 bytes per successful call and slower rejection of a
constructor headed by a different global. The measurement covers both
global lookups. The compiler's allocation contract applies to Term.spine4.
