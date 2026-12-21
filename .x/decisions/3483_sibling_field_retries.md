# Reuse completed checks of sibling function fields

The two directions of an equivalence in ScottLocalesOfScottDomains
kept replacing one another in the [ordinary field witness](3450_ordinary_field_retries.md).
For one pair a diagnostic build charged 239,774 and 334,024 kernel
steps on each repeat while unrelated obligations were being solved.

Keep the existing stamp and its single integer field key. A positive
key names one field. A negative key names the parent of a pair whose
first and second fields both completed expensive checks under the same
stamp. Each child occupies six bits in the path, with codes 1 and 2
for those fields. The two codes differ by XOR with 3. Paths that could
not be represented still have code zero and cannot participate.
The third field, a different parent or a changed stamp requires a
fresh check. Keep the cost boundary, effect guards, and traversal of
all pending obligations.

The four evaluator tests cover both visitation orders, replacement by
a third field, retraction, a nested pair and a failed sibling. The
pinned module still exceeds the standard budget and remains outside
the inventory.

See the [control measurements](../bench/history/2026_12_22_sibling_field_retries/README.md).
