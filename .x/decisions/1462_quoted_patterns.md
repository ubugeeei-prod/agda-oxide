# Reflect closed pattern lambdas from checked clauses

An anonymous case split is compiled as a helper function. Reflecting its
generated name as a user definition loses the patterns and misrepresents
absurd clauses in agda-unimath's reflection definitions.

During the inference and reflection of a quoteTerm operand, retain source
patterns for the local helper identifiers, restoring the surrounding
table on every exit. Keep pending obligations from the enclosing signature
alive while checking a helper. Its own obligations remain due.

Use source rows for order and names. Recover bodies and constructors from
the checked split. Limit the new cases to a closed, single-argument lambda
with simple nullary or unary constructors of unindexed, unparameterized
datatypes or an absurd pattern. Reject unsupported shapes. Indexed patterns,
nested splits and captures need their own telescope reconstruction.

[Original package check and control](../bench/history/2026_12_15_quoted_patterns/README.md)
