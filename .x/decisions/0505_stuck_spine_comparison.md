# Compare a stuck application's spine only when no clause returns its head

`unify.ml` meets an application `f ā ?m` that waits for a metavariable
against `f ā w`, an application of the same function that is stuck for
good on a neutral argument. Comparing the spines solves `?m := w`.
Agda calls this comparing an application of an injective function. agx
does it when f is constructor-headed or when `returns_distinct_head` shows
that no clause, with the fixed arguments substituted, returns an
application of f. Otherwise it postpones. This record states when the
spine comparison loses no solution.

## What is proved

Module `StuckSpines` of [`unify.agda`](../../agda-oxide/semantics/core/unify/unify.agda)
models one function on natural numbers with a clause for zero and one for
suc. `Val` holds normal forms: numerals, variables, and stuck calls `call v`
on a neutral argument. The fixed arguments are folded into the clause
bodies `on-zero` and `on-suc`.

- `spine-solves`: the argument w of a stuck call is a solution.
- `spine-forced`: when no clause body is `call w` (`Avoids w`), every
  solution of `apply ?m ≡ call w` is w.
- `forced-avoids`, `forced-iff`: conversely, if every solution is w, then
  no clause body is `call w`. So spine comparison is exact precisely when
  no clause can return the stuck call.
- `Headed`: a constructor-headed function avoids every stuck call.
- `Recursive`: `g zero = zero`, `g (suc n) = g n`. `g (suc x)` and `g x`
  are the same stuck call, though `suc x` and `x` differ, so solving
  `g ?m ≡ g x` with `?m := x` would lose the solution `suc x`.

## Conformance test

The `metas_test.ml` case "should compare stuck spines only as the stuck
spine model allows" checks three programs:

- With the g above, `g ?m ≡ g x` is postponed, and a later argument
  `?m ≡ suc x` solves it. agx accepts.
- With only `g ?m ≡ g x`, the metavariable stays unsolved. agx rejects.
- With `h zero = zero`, `h (suc n) = suc (suc n)`, `h ?m ≡ h x` is solved
  with `?m := x`. agx accepts.

Pinned Agda 2.8.0 gives the same three answers. A further probe,
`k y zero = y`, `k y (suc n) = suc y` with `k (k b x) ?m ≡ k b x`, has the
solution `?m := zero`, because the zero clause returns the fixed argument,
itself a call of k. Pinned Agda and agx both leave it unsolved rather than
comparing spines and failing. The condition must therefore be checked
after the fixed arguments are substituted, as `returns_distinct_head` does
with its `~fixed` spine.

## Scope

The model omits further arguments that are not fixed, other heads,
clauses that match deeper than one constructor, and how definitional
equality is decided. This is a specification proof and a conformance test
on three programs. It is not a refinement proof about `unify.ml`.

## Later

[0550](0550_injectivity_inversion_in_unify.md) replaces `constructor_headed`
and `returns_distinct_head` with upstream's `useInjectivity`, which covers
this case.
