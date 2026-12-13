# 1070. Preserve level dependencies and expose binders before splitting

In agda-unimath's universal-property-truncation, a product binds a
level that occurs in the join for the codomain. Another summand is
still open. After settling constraints, keep the product dependent
if that join contains the bound level itself. Trying to strengthen
the whole join first loses the distinction between a rigid occurrence
and an argument to an unsolved meta. Follow the rigid case of Agda's
piSort' in Agda.TypeChecking.Substitute. Occurrences under a neutral
function still need a more general analysis.

In strictly-involutive-identity-types a written index determines the
type of an omitted instance. Resume application planning after that
index so that the expected result can constrain the arguments of a
pattern lambda. When its next binder is blocked on an instance, use
ordinary instance resolution and replay pending equations before
splitting. Keep ambiguous, missing and uncovered cases as errors.

TypeTopology's UF.Logic uses syntax with consecutive binding holes.
Require one atom per binder between literal parts, retain binder
order and keep expression holes separated. The notation for Ǝ
also occurs before its syntax declaration. For a direct signature
earlier in the same block, enqueue its notation with the existing
delayed declarations. Install it on binding the target, keeping
earlier uses of the target out of scope.

See [controls and measurements](../bench/history/2026_12_13_level_sums/README.md).
