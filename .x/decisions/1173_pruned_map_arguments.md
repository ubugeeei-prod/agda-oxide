# 1173. Rename the pointwise equality after pruning a composite map

In agda-unimath's universal property of pushouts, the inferred local
pair `let c = (i , j , H)` needs a family for its inner pair. After
pruning, that family can still express the type of `H` as
`(s : S) → i (f s) ≡ j (g s)`. The calls retained for lossy
unification also mention the intermediate types of the compositions.
Those type parameters no longer belong to the family’s scope.

Keep the original call whenever all its arguments can be renamed. On
failure, restore the depth and retry the already computed image in
the same inverse substitution. Extend the existing projection case
to a variable applied to one argument and an applied, defined indexed
datatype. These two forms cover the composite maps and the equality
family. Require lossy mode without active rewriting or operand capture
for the new cases.

Renaming still traverses every surviving argument and index with the
same occurs check and work budget. An out-of-scope argument escapes.
An unconstrained pair remains unsolved. No equality is inferred from
two different applications having the same result.

See the [controls and measurements](../bench/history/2026_12_14_pruned_map_arguments/README.md).
