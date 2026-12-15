# Recover a dependent family under paired recursive projections

A motive for a pair eliminator may be constrained by both projections
of a blocked recursive call. Try a scoped inverse only when the two
projections are in order, belong to a binary eta record, and observe
the same recursive call with the same distinct variables. Require a fresh
final argument used in the result and an earlier variable absent from it.
Without this last witness Agda can leave the motive ambiguous.

Compare the proposed body with the companion equation on independent
fields before installing it. Retain the ordinary guards against solving
protected variables, replay under rewriting and operand capture. The
usual outstanding equation checks still apply.

Two reduced examples checked and five mutations failed with Agda 2.8.0
and every mode of Ag2O. Three Agda type mismatches were reported as
unresolved metavariables by Ag2O. This difference in diagnostics remains.
See [the exact sources and measurements](../bench/history/2026_12_15_paired_projections/README.md).
