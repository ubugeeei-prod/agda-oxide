# 3126. Keep nested inline continuation inputs scoped

Substituting the same input into a chain of inline continuations can
duplicate an entire preceding branch at each application. At a checked
beta redex, retain the input shape in the branch environment instead.
Check every argument and keep the existing inliner's checks on discarded
operands. A later helper can qualify only through an explicit projection
chain from its last binder using earlier canonical fields. Reject calls
into the recursive group. Fall back for guarded, sized, erased,
irrelevant, face, rewriting and captured operands.

Can the same representation help further projections without changing
the recursive calls seen by the termination checker? See the
[measurements](../bench/history/2026_12_21_nested_inline_continuations/README.md).
