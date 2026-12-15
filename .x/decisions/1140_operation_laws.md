# Check an operation before specializing a law

In Cubical.Algebra.Monoid.Submonoid, the local product destructures
dependent pairs. Its carrier becomes known from the domain of a
law. Solving for the product at the unit first loses that information.

In full Cubical mode, look for a pending pattern lambda applied at
a path endpoint under explicit binders. Charge the traversal. If
both functions take an explicit, relevant argument, compare their
first domains and retry pending constructors before checking the
whole law. No endpoint equality or dependent field is discharged
by this scheduling step.

[Tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml) cover the
product and its opposite. A swapped witness, an incorrect law,
a permuted argument and an unresolved proof all fail. Laws that
do not determine the carrier can still leave the operation blocked.
