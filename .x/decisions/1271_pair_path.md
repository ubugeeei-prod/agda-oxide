# 1271. Infer a line applied to a reconstructed pair

In [QuoQ.Properties](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Data/Rationals/MoreRationals/QuoQ/Properties.agda#L123),
`onCommonDenomSym-comm` needs an implicit proof that a binary operation
respects the relation between fractions. Its expected type determines
the proof at a fresh interval coordinate. Three arguments are pairs of
the form `(fst x , snd x)`. The path assignment guard previously
required every argument before the coordinate to be a bare variable.

## Keep the projection information

Allow the pair only for a single fresh coordinate in
[assign_path](../../agda-oxide/semantics/core/unify/unify.ml). Its fields
must be the two direct projections of the same older variable, in
declaration order. Require a defined eta record with exactly one
constructor and two relevant fields. Check the constructor and both
projection identities and exclude sealed declarations. Disable this
extension under rewriting, operand capture or nonunique call inference.

Charge a checker step for each pair inspection after the shape guards.
The spine walk follows the argument list once. Keep the pair in the
substitution so that [Rename.invert_fields](../../agda-oxide/semantics/core/rename/rename.ml)
can check its fields and the ordinary assignment checks scope and
occurrence. In the same trial, check both endpoints and replay the
original equation read-only before committing a solution. Bare variable
spines retain their previous replay conditions.

[WrappedPair.replay](../../agda-oxide/semantics/core/unify/unify.agda) proves
pointwise preservation by eta for a model pair. The evaluator's
implementation of projection inversion remains outside this proof.
Nested projections and records with other arities remain open.

[Compatibility, controls and measurements](../bench/history/2026_12_14_pair_path/README.md)
