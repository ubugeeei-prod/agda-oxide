# Context lookup paths agree

`Context.lookup` resolves a name by scanning `names`, innermost first, in
small contexts. From level 32 it consults `name_indices`, a persistent
map from each name to the level of its latest binding, and converts the
level to a de Bruijn index as `level - 1 - slot`. Callers rely on both
paths returning the innermost binding, since shadowing decides which
variable a name means.

[`context.agda`](../../agda-oxide/semantics/elab/scope/context.agda) now models
the index as the result of adding names from the outermost level up,
with a later binding replacing an earlier one, and proves:

- `index-bounded`: every indexed level is below the current level, so
  the subtraction never underflows.
- `indexed-local`: the indexed path and the linear scan return the same
  index for every name, including absent ones.

This is a specification proof about the model. It does not cover
`Scope.Names` or `truncate`; record 0403 covers the threshold at which
`push_name` starts the index and the rebuild in `with_names`. The executable conformance test
"should agree with the innermost-first scan below and above the index"
binds 70 names drawn from five, so the index starts partway through, and
compares `Context.lookup` with a first-match scan of `names` after every
binding and after `with_names` reverses the names.
