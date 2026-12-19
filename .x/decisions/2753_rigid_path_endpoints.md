# 2753. Check path endpoints for escaping instance indices

A nondependent arrow cannot instantiate its codomain with a type
that depends on the fresh argument. In Cubical Mini, a decision for a
function with a path in its result was choosing the arrow instance
and demanding a decision for Bool itself.

Extend the existing rigid index check through function types. At
PathP, require the family at a fresh point to reduce to a closed
non-record data type. Look for the escaping slot at either endpoint,
including relevant arguments of a call stuck on a rigid variable.
Limit these spines to eight eliminations and share the existing
64-step traversal budget. Do not use this check during rewriting.
Only variables introduced by the original comparison can escape.
A binder introduced while walking the result belongs to the result.

Agda 2.8.0 and the release checker agree on the selected method for
direct and computed endpoints and on the constant outer function.
Both reject the opposite tags. See the [package results and control](../bench/history/2026_12_19_cubical_mini_boolean_properties/README.md).
