# Compare glued sections where they are defined

Cubical.Data.Sequence.Properties compares two maps at the boundary
of a square. Their presentations of a partial type differ off its
face. Reuse the Glue type comparison for the six shared parameters
of glue and unglue. Compare the partial section on each satisfying
face, and the image or input everywhere. Preserve ordinary comparison
for other arities.

In solving mode, first try ordinary spine comparison inside a trial.
Commit only with no pending equations. A face-only first attempt
left an implicit argument unsolved in Foundations.Univalence at line
128. Open flexible sections as whole arguments when solving.
Keep unequal sections conservative even when given a proof that the
function is an equivalence. Full extensional comparison remains open.

[Controls and package results](../bench/history/2026_12_13_strict_descent/README.md)
include an incorrect generic image with the same two endpoints.
