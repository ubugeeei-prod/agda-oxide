# Natural-number literal indices are constructor trees

`unify_indices` decides an equation between a `Nat` literal and a
literal or a constructor without unfolding the literal. Equal literals
agree. `n = zero` holds only for n = 0. `n = suc t` becomes `n - 1 = t`
for n > 0. Every other combination is `Impossible`. Commit 895b9b8 added
the executable cases. No model said why these decisions lose no
solution and add none.

[`indices.agda`](../../agda-oxide/semantics/elab/constraints/indices.agda), module
`Literals`, extends the term model of `Occurs`
([0442](0442_strongly_rigid_cycles.md)). A literal stands for its
constructor tree, with constructor 0 as `zero` and 1 as `suc`. It proves:

- `lit-value`: a literal has the same value under every assignment and
  meaning of the stuck heads.
- `numeral-injective`: different literals conflict.
- `against`: a literal equal to a constructor application is either
  `zero` with no fields and the literal 0, or `suc` with one field holding
  the predecessor. This covers the final `Impossible` branch: any other
  constructor or field count has no solution, and `other` states this for
  constructors other than `zero` and `suc`.
- `suc-step`, `suc-step′`: `suc k = suc t` holds exactly when `k = t`
  holds, so replacing it with the smaller equation keeps every solution.
- `zero-suc`: `0 = suc t` never holds.

The model leaves out literals of other types, which `indices.ml` compares
by value. It also does not show that the elaborator's `ZERO` and `SUC`
builtins are these constructors. This is a specification proof about the
model, not a proof about `indices.ml`. The executable cases "should
decide literal indices against literals and constructors" in
`indices_test.ml` check the implementation against pinned Agda.
