# Rank incoherent candidates for fixed goals

In Foundations.Equiv.Fibrewise both H-Level-of-hlevel and H-Level-∀
wait on their own arguments. The requested H-Level type contains
only bound variables and constants. Agda 2.8.0's checkCandidateForMeta
in TypeChecking/InstanceArguments.hs permits ranking when none of
the trial blockers occurs in the requested type.

Use the sufficient condition that the quoted goal contains no
metavariables. Quote only for competing candidates that include
an incoherent one when some trial is waiting. Keep the original
settled flag for comparing witnesses. Commit still checks the chosen
candidate and its obligations. Goals containing metavariables may
still wait when their blockers are disjoint.

The [selection example](../../agda-oxide/semantics/elab/constraints/instances.agda)
proves the selected Boolean by reduction. Agda and the release
checker accept it. Removing the pragma in the native regression
leaves two candidates and claiming the opposite result fails.
The proof concerns that instance, not the implementation of search.

[Package evidence and controls](../bench/history/2026_12_19_fibrewise/README.md)
