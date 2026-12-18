# Preserve the family of a generalized pair

Comparing a repeated pair with the input to a dependent map can
identify a family from its first use with one inserted under a hidden
lambda. Solving the earlier family loses its scope and leaves the
later family unsolved at generalization.

When comparing the most recently introduced generalizable variable,
prefer solving holes created after that variable. Use the existing
signature boundary for this comparison and restore it on every exit.
Keep the ordinary subtype comparison and final obligation checks.

The smaller example in the regression passes Agda 2.8.0, including
a call supplying all five hidden arguments in order. The previous
checker stopped at the second flip. An experiment abstracting over
the extra binder changed the parameter order and was discarded.
The 45 generalization tests and the differential passed. Equality's
Sigma-cong progresses from line 200 to a constraint at line 227, so
its coverage count stays unchanged.

See the [control measurements](../bench/history/2026_12_19_generalized_pair_families/README.md).
