# Check local where declarations in the source clause's context

An earlier clause can split on an argument that a later clause keeps as a
variable. Agda checks the later clause, including its local declarations, in
the context given by its own patterns. In feature case
`ex24_reject_catchall_body_refinement`, the compiled branch knows that `x`
is `false`, but the source clause binds an arbitrary `x`. Agda 2.8.0
rejects `refl` at the claimed equality `f x y ≡ y`.
[Function definitions](https://agda.readthedocs.io/en/v2.8.0/language/function-definitions.html)

Use the existing clause-function path for an ordinary clause with a local
`where` block when the overlap scan finds earlier specialization. The
helper type-checks the source clause in isolation. The selected leaves of
the original decision tree call the helper with their actual arguments,
preserving branch order. Named `where` modules and clauses requiring
boundary checks, `with`, or `using` retain their existing paths.

The pinned oracle matched all 24 function-definition feature cases. Ag2O
now rejects `ex24` at the same expression. A native test checks reduction
in both the earlier constructor clause and the catchall with a local
function capturing an argument.

[Standard-library checks and measurements](../bench/history/2026_12_14_local_where_clause_context/README.md)
