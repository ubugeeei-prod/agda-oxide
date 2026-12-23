# Compare the shared corner of adjacent face clauses

After 110df6bd5, exercise the grouping rule through a partial
Boolean on two interval variables. Each clause by itself has the
right result type. Their values must also agree where both faces
hold. Agda 2.8.0 with --double-check and the reference checker
accepted two true branches and rejected replacing the second
with false at their intersection.

The release declaration suite and mutual block and sealing
differentials passed. No package count changes.
