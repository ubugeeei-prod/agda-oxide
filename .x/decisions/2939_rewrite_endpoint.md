# 2939. Expose recursive calls in function equality rewrites

In a function equality the last argument can expose a recursive call
needed for a rewrite. For a single rewrite, apply the endpoint headed
by the same definition to a fresh variable and read it back under one
explicit, relevant binder. Preserve a direct match. The existing shifted
comparison must still match the entire needle before substitution.

Both orientations now check. Rewriting at a different index still fails.
Lint and 1,005 named cases passed, including abstraction, rewriting, clauses,
unification and expression tests. How can a rewrite expose an occurrence
under an additional binder without capturing a variable? See the
[measurements](../bench/history/2026_12_21_rewrite_endpoint/README.md).
