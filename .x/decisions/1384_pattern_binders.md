# Let a dependent pattern lambda use its application's target

A lambda such as `λ (y , x , p) → (x , y) , p` can build a dependent
pair whose second component must have type `P (fst z)` at the newly
constructed pair `z`. Inferring its type from `p` first can instead
freeze the index at a projection of the lambda argument.

Classify a leading unannotated explicit pattern like a clause lambda
in application planning. This reuses the constrained operand when the
result is unknown. The placeholder has the operand's type. Checking
the body and equating its value to the placeholder remain mandatory.
Ordinary variable binders keep their previous schedule.

The [experiment](../bench/history/2026_12_14_pattern_binders/README.md)
covers two arithmetic laws and two species modules. The reduced cases
agree with Agda 2.8.0 on both successes and both failures. Leaving
the last component implicit succeeds because the inverse law fixes it.
Reversing the indices or duplicating a component still fails.

The remaining six roots in this survey depend on an unresolved level
in a copattern of the dependent binomial theorem. What information
should be available from the first projection when checking the second?
