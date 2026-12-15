# Distinguish a dependent index from a constant family in a trial

Comparing a constant product instance with a dependent pair can
leave an equation under a lambda. An unknown type introduced by
the candidate outside that lambda cannot be a datatype applied to
the lambda variable. Keeping the equation as a potential solution
makes the valid dependent instance ambiguous.

Inspect only the equations added by this trial. Reject the candidate
when the fresh metavariable has only earlier bare variables as inputs
and the other side ends in a direct use of the new variable in a
relevant datatype argument. Require a closed inductive index type in
Set and an ordinary datatype result in Set. Skip guarded equations,
rewriting, record indices and applied arguments that could carry
the variable. Leave other equations to conversion and roll back
the trial as usual.

The [checks and measurements](../bench/history/2026_12_16_instance_indices/README.md)
cover constant products and indexed vectors. More general dependent
domains would need a comparison that accounts for proof irrelevance
and record eta.
