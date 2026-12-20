# 2918. Restrict the ordinary instance scan to unique inference

The termination change in 2bdd130c8 exhausted the ordinary step budget
on a previously checked pushout dependency. Replaying with the let
readback change alone succeeded. Adding the instance scan reproduced
the resource failure. Lossy inference can retain calls with large
captured environments. Use the existing instantiation traversal there
and keep the new ordinary scan in unique inference. Both paths still
inspect the original instance terms.

Check both decreasing and nondecreasing mutual recursion through solved
arguments in each mode. The focused suites passed 778 cases. Could a
bounded scan skip unused captures and still find every recursive edge? See the
[measurements](../bench/history/2026_12_21_lossy_instance_terms/README.md).
