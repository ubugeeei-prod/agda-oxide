# Constrain inherited indices before generalization

The constructor for weak head lambda forms in logrel-mltt uses a
generalizable term. When its length is solved to the successor of a
fresh index, the omitted length in the target is still open. Inherit
such dependencies before constraining the constructor target. Then
freeze and abstract the remaining variables. Keep written parameters
rigid and retain the full datatype parameter check.

The reduced constructor, including a nested application, passes with
both Agda 2.8.0 and agx. Both reject a different written parameter
and a successor in place of the declared length. The specification
in [generalization.agda](../../agda-oxide/semantics/elab/constraints/generalization.agda)
checks the named argument at its inferred length and the uniqueness
of the predecessor. The original Definition.Untyped passes with
139 definitions. See [measurements](../bench/history/2026_12_13_type_theories/README.md).
