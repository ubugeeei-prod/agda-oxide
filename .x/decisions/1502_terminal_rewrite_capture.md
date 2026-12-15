# 1502. Transport a captured value returned by a rewrite

PLFA `Soundness` returns `xv` from a local clause after rewriting its
captured type. The generated rewrite helper already abstracts the
goal and the clause's parameters. Give it one additional argument for
the captured value returned by the clause when the rewrite changes its
type. Keep the enclosing context in its original order, and give the
extra argument the name used by the body.

This applies to a terminal clause returning a captured variable,
including a parenthesized variable. The rewritten telescope validates
the type of the extra argument before the equation is matched with
`refl`. A capture needed by the rewrite equation stays in the original
telescope.

Reordering the captures in `e9d1fafea` changed the arguments to sibling
definitions in `permission_calculus` and `editor.units`. Keeping both
versions of a capture in scope for arbitrary expressions also accepted
a call that Agda rejected. The narrower rule applies to the returned
value. The [differential controls](../../agda-oxide/semantics/elab/clauses/abstraction_test.ml)
exercise the rewrite, its omission, the wrong proof, a sibling call,
and a with-expression that splits a captured variable.

[Package replay and timings](../bench/history/2026_12_15_terminal_rewrite_capture/README.md)
include both regressed modules and the restored `Soundness` module.
