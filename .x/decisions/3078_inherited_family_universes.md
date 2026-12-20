# 3078. Link the result levels of inherited function families

A family inherited from a solved lambda can also be the direct
implicit argument of another function. Both occurrences have to agree
on their universe before the telescope becomes rigid. Require the
same metavariable and full outer context, relevant explicit binders,
convertible domains and fresh direct levels. Unify the levels before
generalization. Skip cumulative and rewriting contexts.

What accounts for the change in the reported definition count since
the first successful Sigma-cong check? See the
[measurements](../bench/history/2026_12_21_inherited_family_universes/README.md).
