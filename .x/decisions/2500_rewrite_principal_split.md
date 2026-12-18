# Exclude splits on other arguments from projection candidates

Agda 2.8.0's `Agda.TypeChecking.ProjectionLike.makeProjection`
requires all matching to inspect the principal argument. In substitution
extension the type suggests a principal argument but the clauses split
on a later natural number.

Inspect the first split after a prefix of plain binds, where slots
still coincide with argument positions. Keep the previous conservative
guard when the tree does not give that evidence. The existing rejection
for a split on the principal datatype still passes.

Agda with double checking and the updated checker accept the proved
rule on a function with a later split. The pinned module still stops at
line 133, now on the higher-order pattern inside the rule.

See the [control measurements](../bench/history/2026_12_18_rewrite_principal_split/README.md).
