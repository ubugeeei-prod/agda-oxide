# 2971. Recover nested tails after copying a parameter

A refinement can copy an earlier parameter into a pair and leave
a chain of free second projections. Pass that tail to a new typed
meta only when the source is still a bound variable and every
projection belongs to the same relevant eta pair. Keep the original
argument for existing metas, rewriting, capture and unexpected shapes.

Extend inverse substitution to three or four binary projections.
Encode paths with a leading bit, preserve field order, and reject
a whole variable or a prefix together with a descendant. Test both
insertion orders, distinct siblings and the depth boundary. Preserve
the earlier nullary and rigid blocked head rules when combining them
with the partial context refresh.

Do larger clients still require deeper inverses after the heap
weakening proof is checked? See the
[measurements](../bench/history/2026_12_21_copied_pair_tails/README.md).
