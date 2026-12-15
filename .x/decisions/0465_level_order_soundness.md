# The level order never admits a larger sort

`level_leq` in `unify.ml` decides a ≤ b by normalizing a ⊔ b with
`level_maximum` and checking that the result is `level_equal` to b.
`sort_leq` uses it to check that a constructor fits in its datatype's sort.
The rule that, without K, every index type fits in the data sort needs the
same order. agx does not check that rule at this commit. With
`--without-K`, pinned Agda 2.8.0 rejects both of these declarations with
`NotLeqSort`, and agx accepts them:

```agda
data N : Set where
  z : N

data Is : Set → Set where
  nat : Is N

data Eq {A : Set₁} (x : A) : A → Set where
  refl : Eq x x
```

A lane owns the fix. This record states the order it can rely on.

The section "The level order is sound" of
[`unify.agda`](../../agda-oxide/semantics/core/unify/unify.agda), module
`LevelOrder`, models a normal-form level as a constant and a list of atoms,
each a variable plus an offset. Its value under an environment is the
maximum of the constant and the atoms' values. `maximum` follows
`level_maximum`: it inserts the right atoms into the left, keeps the larger
offset of a shared variable, and drops a constant that some offset reaches.
`equal` follows `level_equal`. The section proves:

- `leq-sound`: if `leq a b` holds, then a ≤ b under every environment. A
  check built on `level_leq` therefore never admits a larger sort.
- `leq-closed`: on closed levels, `leq` holds whenever c ≤ d.
- `fits-sound`: the without-K index rule built on `leq` admits only index
  types whose sorts are below the data sort in every environment.
- Evaluated examples: `Set₁` does not fit `Set`, as in `Is` and `Eq`
  above. `Set a` fits `Set a` and `Set (suc a)`, and `Set₁` fits
  `Set (suc a)` once the constant is absorbed. `Set a` does not fit
  `Set b`, and `a-not-below-b` shows that rejecting it is right.

Completeness with variables is not proved. It needs the normal-form
invariants: distinct variables, and a constant that is zero or above every
offset. Without completeness, an incomplete `level_leq` could reject a
valid program but cannot accept an invalid one. The model compares atoms
as numbered variables. It omits metavariables and blocked atoms, and it
omits the case of `level_maximum` that puts a single new left atom first
rather than last; `level_equal` ignores atom order. This is a
specification proof about the model, not a proof about `unify.ml` or
`datatypes.ml`. A conformance case for the declarations above belongs with
the fix.
