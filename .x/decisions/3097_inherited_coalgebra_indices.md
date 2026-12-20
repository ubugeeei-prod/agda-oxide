# 3097. Inherit an outer index after splitting a record

A record split can leave an implicit argument applied to exactly
the accessible outer variables, even when a later binder is present.
Check the shared bound and telescope tails, the ordered spine of rigid
variables and independence of the type from every newer binder.
Use the existing occurrence check including binder annotations.

Can other generalised variables inherit a pruned argument in a
signature with a split parent? See the
[measurements](../bench/history/2026_12_21_inherited_coalgebra_indices/README.md).
