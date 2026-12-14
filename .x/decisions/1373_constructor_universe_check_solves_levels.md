# 1373. Let the universe check of a constructor solve argument levels

Agda 2.8.0 accepts

```agda
P : ∀ {a} → Set a → Set a
data T : Set₁ where
  t : ∀ {A K} → P K → (A → K) → List A → T
```

Here nothing but the universe check fixes the level of `K`. `P K` gives
`K : Set ℓ` for a metavariable `ℓ`. When it checks a constructor's type,
`fitsIn` compares the sort of each argument with the datatype's sort,
and `leqLevel` simplifies `lsuc ℓ ≤ 1`. It subtracts the common offset
to get `ℓ ≤ 0`, then solves `ℓ := 0` by the rule that every component
below zero is zero. Unsolved metavariables are only reported after that.

Before this change, Ag2O reported "unsolved metavariable" at `P`. Its
`level_leq` encodes `a ≤ b` as the equation `a ⊔ b = b` and decides it
in read-only mode, after the constructor's metavariables have already
been checked. The combined sort of the dependent constructor type also
hid `ℓ` behind a postponed equation.

## Decision

`Unify.solve_level_leq` performs the solving steps of upstream's
`leqLevel`, in upstream's order:

- `0 ≤ b` holds.
- In `as ≤ 0`, each atom is solved to zero.
- A closed level at or below `b`'s lower bound holds.
- A rigid right side below the left lower bound fails.
- A maximum below a single component is split.
- A common offset is subtracted from both sides.

It only assigns metavariables. The existing `sort_leq` still decides
the check, so a sort that did not fit before still does not fit.

`Datatypes.solve_constructor_levels` walks the constructor's
telescope. It compares the sort of each argument with the data sort in
the argument's own context. It runs before `Metas.finish_declaration`,
and only when the constructor's sort has a metavariable and does not
yet fit. Record fields use the same step on each field's sort. Under
`--cumulativity` the constructor sort is computed later, and the step
is skipped there ([`1359_universe_cumulativity`](1359_universe_cumulativity.md) owns that path).

## Sort metavariables stay open

Upstream gives an unannotated binder used only as a type,
`∀ {K} → K → T`, a *sort* metavariable. Its check
`univSort _s ≤ Set₁` waits, so Agda rejects that constructor with
unsolved constraints. Ag2O stands in for such a sort with `Set ℓ` and
a fresh level `ℓ`, which `Sizes.open_sort` records in
`session.open_sorts`. `open_sorts` now records these levels in every
module, not only under `--sized-types`.

`Sizes.open_sort_level` keeps such a level unsolved in three cases:

- it is in `open_sorts`;
- pruning replaced it, so its birth is in `open_sorts`;
- `Metas.used_function_sort` gave it as the outer level of an open
  codomain.

An open level becomes solvable once a written level metavariable made
during the same declaration is solved to it. One example is `P`'s
implicit `{a}` when `(A → K)` precedes `P K`. In that case Agda solves
the sort metavariable to `Set a`.

## Evidence

Pinned Agda and Ag2O now agree on 17 probes:

- Accepted: constructors and record fields whose argument level comes
  from `P K`, in either order, with and without a `List A` argument.
- Rejected: an argument in `Set`, an unsolved `ℓ ≤ 1` under `Set₂`,
  `lsuc ℓ ≤ lsuc b`, a function signature (no universe check), and
  binders with only an open sort.

The owned cases are
[`ex24_argument_level_from_sort`](../fixtures/owned/features/ch28_universe_levels/ex24_argument_level_from_sort.agda)
(accept) and
[`ex25_argument_sort_unsolved`](../fixtures/owned/features/ch28_universe_levels/ex25_argument_sort_unsolved.agda)
(reject).

The baseline for the comparisons below is `main` at `51d16533c`:

- Owned fixtures: all 1396 files give equal output.
- Cubical `f92da774`: equal output on 163 files, the 150-file sample
  plus the `--lossy-unification` files. All of them are accepted by both.
- Time on `agda-oxide/semantics/core/unify.agda`: the mean child CPU time
  over three rounds of 40 runs is 79.9 ms before and 80.7 ms after, within
  the noise of a loaded machine. Peak memory is 27.8 MB before and
  27.9 MB after.

The extra step runs only for a constructor whose sort has a
metavariable and does not yet fit.

## Open questions

- Forced constructor arguments are not exempted the way upstream's
  `fitsIn` exempts them.
- A written level that unification solves to an open level made in an
  earlier declaration still counts as open.
