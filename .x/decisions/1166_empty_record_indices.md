# Discharge fieldless eta records in symbolic index equations

The pattern lambda at line 86 of agda-unimath's
[`foundation-core.maybe`](https://github.com/UniMath/agda-unimath/blob/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817/src/foundation-core/maybe.lagda.md#L86)
matches a proof between two reflexivity proofs. Reconstructing the
index of `refl` requires comparing `inr star` with itself. The symbolic
solver could decompose `inr` but stopped at `star`, the constructor of
a fieldless eta record.

In the [symbolic reconstruction](0743_indexed_injectivity.md),
consume that equation only when the constructor identities agree and
both spines are empty. Require a defined eta record with no indices,
projections or constructor fields. Its field telescope contributes
zero new equations. Continue with every remaining equation and keep the
existing checks that reconstruct both endpoints. This leaves the
64-slot bound and refusal of reflexive variable equations unchanged.

The [specification](../../agda-oxide/semantics/elab/constraints/indices.agda)
constructs a contraction and its computation rule for a sum with this
endpoint. The [controls and measurements](../bench/history/2026_12_14_empty_record_indices/README.md)
include a neighboring variable and a record with a payload. General
record telescopes in symbolic unification remain open.
