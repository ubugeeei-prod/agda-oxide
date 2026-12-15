# Compare unforced captures after solving

A retained call can solve arguments before comparing its images.
The old guard then prevented structural comparison of lambda
environments for the remainder of the conversion. Opening both
lambdas instead can expand a shared subexpression exponentially.

Keep the solution guard on evaluated terms and completed comparisons.
Allow the existing bounded test of *raw* environments throughout the
same conversion, outside rewriting and operand capture. It reads
metavariable identifiers and spines without consulting solutions.
An assignment or rollback changes the interpretation of both copies
together. A failed comparison still falls through to conversion.

The [regression](../../agda-oxide/semantics/core/unify/unify_test.ml)
compares two depth-22 graphs after assigning a captured metavariable,
rolls back and assigns it differently. Both trials must distinguish
the opposite leaf. The previous implementation exhausts 200,000 steps.

[The group equivalence probe](../bench/history/2026_12_13_capture_identity/README.md)
now fits the default budget. Which repeated work dominates the
composition proof for two equivalences?
