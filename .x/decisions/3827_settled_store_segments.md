# Exclude pending slots on both sides of the completed prefix

A nested record can duplicate an inferred functor throughout its proofs.
A store containing no pending slot lets the checker rule out such a
dependency without expanding those proofs. The completed part of the
store may contain a frozen parameter kept by the declaration. Require
every newer slot to have a solution.

The [store model](../../agda-oxide/semantics/elab/constraints/metas_closed.agda)
proves that one waiting slot anywhere prevents a positive answer. It
also excludes a kept parameter in the newer segment. Classify slots
at the time of the inquiry. Maintaining the completed boundary across
retraction and checking whether a parameter remains kept are separate
implementation obligations.

Agda 2.8.0 with double checking accepted the safe specification. All
four evaluators at 1630a0d70 checked 37 definitions. Can this save the
remaining budget for the strong monoidal coherence laws?
