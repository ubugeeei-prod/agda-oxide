# Keep erased parameters in inferred pattern lambda types

A local pattern lambda can be inferred before its use determines
the function type. The placeholder for this type was created in the
runtime context. When the type depends on an erased parameter,
unification then prunes that parameter from the types of its callers.

Create the type placeholder in the full context, as for an
unannotated lambda domain. Keep the pattern matching and the body
in their original checking mode. No term hole gains access to an
erased value.

Agda 2.8 and the regression accept the local identity over an
erased type and reject both an erased result value and an open
body. The previous checker left the identity unsolved. In Equality,
`Erased/Level-2` proceeds past the unsolved argument at 353:15 but
reaches the checking resource limit. It remains uncounted.

See the [control measurements](../bench/history/2026_12_21_inferred_pattern_lambda_scope/README.md).
