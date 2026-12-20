# 3012. Refine a projected field at a constant function

A projection can be fixed by a function that ignores its argument.
Require an explicit relevant binder and a literal constructor body.
Check the constructor against the instantiated codomain of the field.
Require a fully defined, unindexed datatype without parameters.
Reuse the ordinary eta and relevance checks. Only a new typed hole
may receive the remaining projection, outside rewriting and capture.

A lambda mentioning the receiver could create a cycle. What further
closed bodies can be recovered without introducing that dependency? See the
[measurements](../bench/history/2026_12_21_constant_pair_index/README.md).
