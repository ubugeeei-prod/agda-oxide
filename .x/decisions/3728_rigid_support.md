# Decide what to prune before unfolding a call

`ZCohomology.RingStructure.RingLaws` of Cubical f92da774 exhausts its budget
in `left-fst≡right-fst`. One of its steps is `cong (_+ₖ (z ⌣ₖ ∣ base ∣)) q`,
whose dimension is implicit. While the dimension is unsolved, solving a
metavariable applied to a non-variable argument decides which arguments to
prune. Both halves of that decision unfolded every cup product they met: the
search for a variable outside the result, and the collection of the variables
of the result. The search alone took 39.1 million steps on one equation, and
answered that nothing could be pruned.

- `within` reads the call of an argument without its reduct. A reduct has no
  variable that its call lacks, so finding no outside variable there settles
  the question. It visits at most 128 nodes and falls back to the complete
  walk. The equation above takes 6 steps. The Agda file proves the case of a
  call whose reduct copies its arguments; it leaves out binders and
  metavariables.
- `pruning_variables` keeps calls folded in cubical sessions with lossy
  unification. The support can then only grow, so an argument may be kept
  that was dropped before, but none is dropped that was kept.

Both live in the new `unify_rigid_support.ml`, with the scans that
`unify_metavariables.ml` and `unify_rigid_patterns.ml` held.

A reduced module with that one definition takes as long as the same module
with the dimension written out, 24 s each with eleven checks running at once.
It took about twice as long before. RingLaws still exhausts its budget:
comparing the two composites of `left-fst` unfolds the same products again.
