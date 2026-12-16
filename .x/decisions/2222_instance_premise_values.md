# Preserve instance premise values during matching

A candidate can require an instance indexed by a witness that
unification already determines. Evaluating that argument after result
matching can return the witness itself. A delayed search then loses the
identity of the obligation and a second candidate triggers an internal
error.

Save the argument value already computed to open the next binder.
Its flexible head identifies the obligation through both the trial
and the committed search. Conversion still compares the selected
witness with the assignment. Irrelevant binders keep their separate
search metavariables.

[Measurements and controls](../bench/history/2026_12_16_instance_premise_values/README.md)
