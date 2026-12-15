# Inspect the body of a partially applied predicate

Sheafification.Base passes a record containing the type being defined
to a compatibility predicate in a dependent pair. Treating the whole
record as one argument hides how the predicate actually uses its fields.

Agda 2.8.0 returns a lambda for a compiled clause that reaches
`Done` with arguments left to bind. See
`Agda/TypeChecking/CompiledClause/Match.hs` and
`Agda/TypeChecking/Reduce/Fast.hs` in the pinned implementation.

For a constructor type, open one missing binder when the supplied
arguments include a constructor and the function is a sequence of
binders ending in a body. Scan the body with the original polarity
and a fresh variable. Charge the traversal and restore depth even
on failure. Keep splits, projections, builtins, sealed functions
and functions with rewrite rules on the ordinary path.

Checking only membership in the dependency graph was insufficient.
It missed a predicate written before the first datatype in the same
mutual block. Require the function to predate the entire block.
The [regressions](../../agda-oxide/semantics/elab/datatypes/positivity_test.ml)
cover the accepted predicate, a negative occurrence, a case split
and the mutual example. All four agree with Agda 2.8.0. Support for
additional missing binders remains open.

See [the original modules and control](../bench/history/2026_12_13_type_category/README.md).
