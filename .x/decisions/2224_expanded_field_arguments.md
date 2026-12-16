# Invert an eta-expanded function field

The equality library supplies a projected inverse to a metavariable
in `Equivalence.agda` at line 530. One pending equation is equivalent to
`?F p g x (λ i → r .op i) ≟ g x (λ i → r .op i)`. The ordinary sparse
inverse knows about projections but cannot invert an arbitrary lambda.

Contract this exact application when the explicit, relevant, unerased
binder has no tactic or open level dependencies. The receiver must come
from a closure slot outside the lambda and be a bare rigid variable. Charge
the slot lookup to the work budget. Skip this contraction during operand
capture or rewriting. Keep the ordinary projection checks, including
disjointness from the receiver and uniqueness of the field. Renaming the
right side under the same inverse still rejects any escaping variables.
This is a restricted counterpart of handling projected variables in
Agda's `inverseSubst'` in `Agda.TypeChecking.MetaVars`.

The colocated Agda example computes the inferred function at fresh inputs.
Native checks also reject a receiver bound inside the lambda, a different
argument, an erased or irrelevant binder, a nested receiver, a duplicate
field, and both orders of the whole receiver alongside its field. Those
are conformance checks. Completeness for general lambda applications
remains open, including equivalent prefix calls through a definition.

[Verification and costs](../bench/history/2026_12_16_expanded_field_arguments/README.md)
