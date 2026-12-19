# Rewrite a stuck projection on a postulated receiver

Calf's amortized example observes a coinductive value after a cost
step. The step is a postulate. Its own rules simplify some inputs, but
the observation has a separate rule when the step stays stuck.

## Decision

Check the owning record, field identity and relevance before treating a
projection of an unparameterized non-eta record as a unary rewrite head.
Require the same postulate and convertible application arguments before
and after evaluating the receiver. Follow generated module copies back
to the original postulate and compare their captured arguments as well.
Reducing a user-defined alias to the postulate would register an extra
rule that Agda ignores with a RewriteLHSReduces warning.

For a closed eta record argument such as the cost monoid, quote the
checked value and require positive agreement in the existing comparison
at match time. Decline free variables and unresolved metas. Failure to
establish equality leaves the comparison undecided. Dispatch the field
rules through the existing matcher when a definition or blocked call
stays stuck after ordinary projection.

## Evidence and limits

Agda 2.8.0 accepts the applied-module example and rejects the proof
with another module argument. It also rejects the attempted use of
the alias rule. The executable tests cover those cases, a different
function field in the cost record, a different receiver and an
incorrect result. See the [Calf replay and control measurements](../bench/history/2026_12_19_calf_simple/README.md).

Parameterized fields still need a way to recover parameters from the
receiver without binding any variable from an erased projection prefix.
