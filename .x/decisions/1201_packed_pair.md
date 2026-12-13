# Infer an inverse through one packed pair

Cubical.Categories.Equivalence.WeakEquivalence first needs a left
inverse of a function packing a record's fields. Two later conversions
in the same file involve paths and transport. Use the following rules
independently of the names or library of the declarations.

1. For a stuck equation `?g Γ (pack (p x) (q x)) = x`, accept either
   order of the two projections of the same variable. Both records
   must admit eta and both must have exactly two relevant fields.
   Expand the result in declaration order. Ordinary assignment takes
   the inverse of the full argument spine and checks scope. The
   `WrappedPair` proofs in `unify.agda` check the resulting maps on
   arbitrary natural number pairs in both orders. They specify the
   computation and do not verify the implementation.
2. A generic path applied to an interval can reduce to a saturated
   copattern call. Face substitution can later replace the interval
   by an endpoint after the path eliminator has been consumed. For a
   rigid call without record eta, follow the binders of its checked
   tree and inspect the declared type at the prefix. Only a final
   path provides an endpoint. A function with an interval domain
   provides none. Skip this recovery under operand capture or active
   rewriting. Independent projection checks still reject a clause
   that contradicts a boundary.
3. A partially applied `primTransp` with three arguments still expects
   a source element. Compare it with a named function by the existing
   function comparison. This checks both Pi types, then compares both
   applications at one fresh variable. Keep the existing guard for
   transport of a path whose source element is already supplied.

[Measurements and oracle checks](../bench/history/2026_12_14_packed_pair/README.md)
cover all three steps. General inversion of larger argument records
and recovery through intervening projections remain open.
