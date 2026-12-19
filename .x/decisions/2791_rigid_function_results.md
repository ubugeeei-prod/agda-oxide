# 2791. Check rigid results when a composition trial wakes a function equation

In Algebra.Magma a trial for composition of relations exposes an old
constraint comparing `A → B` with `?X → ?Y → Set ℓ`. The first domain
can still be open. The codomains already disagree when B is a bound
type parameter. Leaving that trial in the pool blocks ordinary function
composition.

For an unguarded cubical equation woken by this trial, inspect one
codomain on each side at the same fresh variable. Exclude the trial
only for an arrow against a bare rigid variable or a frozen parameter.
Keep ordinary wake handling for flexible results, matching arrows,
rewriting and operand capture. The native test checks both orientations
before and after freezing a parameter. The package test exercises the
full search with competing defaults.

[Package checks and control](../bench/history/2026_12_19_cubical_mini_magmas/README.md).
