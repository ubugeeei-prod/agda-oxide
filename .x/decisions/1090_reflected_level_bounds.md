# Keep level bounds from successful reflected computations

The local helper in Cubical.Algebra.Lattice.Base calls a macro before
its use has fixed the universe. A nested `catchTC` can complete with an
unguarded level bound that a later unification settles. Rejecting the
branch at this point prevented the normal level solver from seeing it.

Retry the new constraints inside the trial. If only unguarded level
equations remain, restore the trial's outer queue and return those
equations to the caller on commit. Keep rollback on contradiction and
keep refusing to commit other pending constraints. A surviving bound
still has to be solved before the declaration can be accepted.

When two atoms equal the same three-atom maximum, they must be equal
to each other. Search only the first 32 pending equations with a work
charge. Require the same three flexible atoms in order, an unguarded
comparison and the existing eligibility checks. Keep the outstanding
constraint on the third atom.

All 202 conversion and 49 metaprogramming cases passed, along with the
reflection differential. The controls cover rollback, unsolved bounds,
a guarded equation and a different third atom. See the
[original library checks](../bench/history/2026_12_13_lattices/README.md).
