# Keep the opened field name until reduction

Opening a record module creates a field name that already captures
a receiver. Inference quotes this copy with its written arguments.
Reduction exposes the projection and the receiver instead.

If a field copy has no recorded count of module parameters, use
the local prefix only when lookup finds that exact copy. Apply the
same rule to quotation and unquotation. Require a representable
application before exposing the copy. For reduction follow only
unsealed copies pointing directly to their registered predecessors
in decreasing definition order. Keep the [receiver check](3623_projected_relation_arguments.md)
at the final projection.

The first trial included the ambient context as extra arguments.
Agda 2.8.0 with double checking and all four release modes now agree
on nine probes covering both names before and after reduction, a
literal instead of addition, renaming, reexport and an invalid proof.
The pinned Propositional root still checks 236 definitions.

The parametrised tests still stop at 52:13. What syntax survives
when the receiver itself is a projection? No file is credited.

See the [control measurements](../bench/history/2026_12_23_opened_field_receivers/README.md).
