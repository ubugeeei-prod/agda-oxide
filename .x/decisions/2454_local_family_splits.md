# Retrying splits on postponed local families

A closed local signature can depend on a type computed by a previous
helper whose own record split is waiting for an implicit universe.
TypeTopology's magma composition tried to split a homomorphism before
the checker had compiled the definition of its type.

While an earlier local definition waits, let a stuck split enter the
existing retry queue even if its own signature has no open arguments.
The ordinary checker retries helpers in source order and disables
postponement on the final pass. Mutual blocks outside local declarations
retain their signature requirement.

Agda 2.8.0 with double checking and all four modes agree on a reduced
pair example and its computation proof. They reject a wrong field,
an unresolved goal, a recursive helper and recursion into the enclosing
clause. The previous build failed at the valid split. The definition,
instance, expression, clause, coverage differential and unification
suites passed 673 cases.

See the [control measurements](../bench/history/2026_12_18_local_family_splits/README.md).
