# 3455. Verify the large egroup and both enclosing indices

The large egroup example uses the free construction on a type.
The two indices each introduce zero definitions of their own.
They import the earlier constructions in different contexts.
Count each only after checking its entire import graph with the
pinned source and default checking limits. The separate
`Groups.Large` example is still open. See the
[measurements](../bench/history/2026_12_21_egroup_large_and_indices/README.md).
