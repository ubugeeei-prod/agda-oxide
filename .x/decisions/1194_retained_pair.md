# 1194. Reconstruct pair families through retained projection calls

In agda-unimath's decomposition files the structure identity principle
leaves two nested families to infer. The first equation has the shape
`?D Γ (fst t) (snd t) k = Σ (C t) (Q t k)`. The nested one can have
a function type as its result, with the whole pair t under that binder.

Extend [pair reconstruction](1069_cone_families.md) in
[Unify.try_stuck_family](../../agda-oxide/semantics/core/unify/unify.ml).
The evaluator can retain the source call together with the computed
projection for inference. Recognize a single projection of a variable
in that result exactly as in the ordinary pattern inverse. Pass the
original spine to inversion, including trailing variables. Both fields
must come from the same relevant eta pair. Under a function type,
renaming extends the inverse with the newly bound argument.

A retained call inside the family can mention a pruned universe
parameter. [Rename](../../agda-oxide/semantics/core/rename/rename.ml)
still tries the call first. When this fails, the additional retry is
limited to a reconstructed pair in lossy inference, outside operand
capture and rewriting. Check a variable or global result, or a constructor
of that pair, against the same inverse. A missing variable that remains
in the computed result still blocks the solution. The retry does not
admit arbitrary closures or remove arguments from a stuck function.

[The source equality](../../agda-oxide/semantics/core/unify/unify.agda)
checks the eta reconstruction law under a function binder. It does
not establish correctness of the evaluator's retained calls. Tests
cover ordinary and retained projections, field order, escaping variables,
repeated fields, mixed records and a record without eta.
[Oracle checks and measurements](../bench/history/2026_12_14_retained_pair/README.md)
