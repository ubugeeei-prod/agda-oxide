# Compare lambdas inside repeated rewrite arguments

Calf's bind beta rule repeats a type code containing a dependent pair.
Two evaluations can allocate separate closures for its second component.
Compare equal closed levels and open both compatible lambdas on the
same rigid variable. Use descending temporary levels from the top of
the integer range, separated by the evaluator's bounded recursion depth.
Source levels grow from zero. Compare bodies with the usual depth and
step checks. Failure to match a body leaves the function comparison
undecided because the evaluator lacks its result type.

Agda 2.8.0 with --double-check and native tests agree that two nested
lambdas returning the successor of the outer variable match. Changing
one to use the inner variable fails. Both Calf sorting cores now check
in four modes. The previous 34 Calf successes also pass in reference
mode. Decalf.Basic still fails, now at line 45 instead of line 52.
See the [control measurements](../bench/history/2026_12_18_repeated_families/README.md).
