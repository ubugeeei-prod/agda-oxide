# 2726. Reciprocal bounds on a join of two local levels

Logic.Omniscience requires a level m bounded above and below by the same
join of two local levels. The equations m = m ⊔ i ⊔ j and
i ⊔ j = m ⊔ i ⊔ j together force m = i ⊔ j. Neither alone determines m.

Match flat, unshifted maxima with the same rigid pair and identical
application of m. Require distinct variable arguments that include both
levels. Look for the opposite unguarded equation among at most 32 pending
constraints, charging each inspection, then delegate the assignment to
ordinary unification. Other cases remain subject to existing constraints.

Tests cover both orders, rollback, one-sided and guarded bounds, different
levels, reordered arguments, missing slots and repetitions. See the
[package check and control](../bench/history/2026_12_19_cubical_mini_omniscience/README.md).
