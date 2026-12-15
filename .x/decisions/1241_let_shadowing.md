# Rebind completed values in one let block

In logrel-mltt's `Definition.Typed.Weakening`, a product proof first
binds `ρu` to the weakened proof. The next binding uses substitution
to give that proof a new type under the same name. Grouping both
lines as clauses of one function loses the first result.

Without a pending signature, each inferred local definition stands
on its own. Only a completed let in the current block can release its
declaration name. Leave the previous value in scope while inferring
the next right-hand side. If a new signature temporarily hides the
value, remember its binding in the existing outer scope for checking
the nonrecursive clause. The captured term keeps the old global id.
Keep the normal grouping for a signature and require one valid clause.
Do not release pending signatures, top-level definitions or where names.

[Tests](../../agda-oxide/semantics/elab/clauses/definitions_test.ml) check
both inferred and typed bindings, references across a later rebind,
rejection of self references, duplicate signatures and wrong results.
In 18 small cases Agda 2.8.0 with double checking and all four Ag2O
evaluators agreed on 12 acceptances and six rejections. Repeated
constructor patterns still fail the let pattern check.
The [measurements](../bench/history/2026_12_14_let_shadowing/README.md)
include a control with distinct names. Overloaded pattern synonyms
inside untyped bindings remain open.
