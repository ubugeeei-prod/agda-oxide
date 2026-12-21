# 3360. Retain both indices of inferred local relations

Nested inferred local types in lossy mode can expand both
sides of a relation before checking a local proof. Keep the
applications when reading back a completed single-constructor
datatype with two indices and four arguments. Require the
existing local prefix, no shadowing, no open block, no active
solution trail and no endpoint read. Leave the actual proof
and its enclosing use to the usual checks.

Does the separate expensive comparison in Iterative.Ordinals
also involve a local type? See the
[measurements](../bench/history/2026_12_21_inferred_relation_indices/README.md).
