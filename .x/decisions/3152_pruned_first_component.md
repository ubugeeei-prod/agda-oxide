# Recover an in-scope first component of a pruned call

In lossy inference a call can retain a pair whose second field has
left the metavariable's scope. If the call itself still fits, keep it.
Otherwise retry a bare variable only when it is also the first field
of the final binary constructor argument. The existing inverse checks
the variable's scope and chooses the correct slot. No new reduction or
assignment is made by this test. Preserve the existing rules for eta
pairs, capture, rewriting and unique inference.

A broader retry of arbitrary variables broke the negative type operator
case. Keep that rejection and test reordered slots, a missing variable
and a different result. All 52 renaming and 384 unification cases passed
along with the targeted elaboration suites.

In Agda Unimath's `orbits-permutations` the first projection of a type
with cardinality is the carrier itself. The original unsolved argument
at 1566:36 no longer stops checking. A later conversion exhausts the
step budget, so the file stays uncounted. Can repeated comparisons of
retained calls be reduced without omitting any obligations?

See the [control measurements](../bench/history/2026_12_21_pruned_first_component/README.md).
