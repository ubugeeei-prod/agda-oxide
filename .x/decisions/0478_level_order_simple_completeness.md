# The level order is complete on simple levels

[Decision 0465](0465_level_order_soundness.md) proved `level_leq` sound on
a model of normal-form levels and complete only for closed levels. An
incomplete order would reject valid datatypes, such as one in
`Set (suc ℓ)` with a field in `Set ℓ`, whose sorts mention a variable.

Module `LevelCompleteness` of
[`unify.agda`](../../agda-oxide/semantics/core/unify/unify.agda) proves the
order complete for simple levels: a constant n, or one variable plus an
offset, ℓ + k. These are the levels of `Set n` and `Set (ℓ + k)`, which
most datatype and index declarations use. It proves:

- `holds-leq`: the check accepts every pair that `Holds` lists. Those
  are two constants in order, a constant at most the offset of a shifted
  variable, and one variable with offsets in order.
- `order-holds`: every pair of simple levels ordered in every
  environment is in `Holds`. A shifted variable is never below a
  constant, and two different variables are unordered. `at` builds the
  environment that shows each.
- `simple-complete`: with `leq-sound`, `leq a b` holds on simple levels
  exactly when a ≤ b in every environment.

Levels with several variables, or with a variable and a constant
together, such as `Set (ℓ ⊔ 1)`, are not covered. The model keeps the
omissions of 0465. This is a specification proof about the model, not a
proof about `unify.ml`.
