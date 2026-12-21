# 3379. Infer an eta record before checking motive indices

Waiting for a later argument can tie the inferred domain of
a motive to a particular pair of indices. The negative branch
of the decision procedure in Tools.Product then cannot
generalize its second projection.

When a visible pattern names a single eta constructor with
no fixed specialization, let the usual record binder infer
the flexible domain first. Use constructor resolution in the
operator's own scope for infix patterns. Keep waiting on
blocked decoders and ambiguous or non-eta constructors. The
binder still checks the record, its fields and the body.

Can other nested motives infer their domains before their
indices without changing the treatment of overloaded names? See the
[measurements](../bench/history/2026_12_21_eta_record_motive/README.md).
