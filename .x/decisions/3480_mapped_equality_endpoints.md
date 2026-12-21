# Infer the endpoints of mapped equalities before their proofs

In TypeTopology's `Ordinals.Exponentiation.RelatingConstructions`,
the two list heads share a projected value but contain different
proofs of decrease. Checking reflexivity first made both heads use
the first proof. The release checker at db227a6b0 rejected line 550.

In non-cubical lossy inference, recognize the application of a unary
section or named binary map to corresponding endpoints in a two-index
relation. Require the same relation in each proof and result, with one
constructor and an independent map codomain. Use the target carrier
to guide the choice of constructor. Check the map before the proofs
so that comparison with the result supplies the distinct endpoints.
For cancellation through a family, inspect only a saturated definition
with a single body under binders. This changes operand order only.
The map, both proofs and the full result still have to type-check.

The reduced example includes an overloaded list constructor, a pair
section and cancellation for a projection. Agda 2.8.0 and the new
checker accept the distinct proofs and reject a mismatched head,
a mismatched tail and a missing proof. All four checker modes now
accept 712 definitions in the pinned module under the original limits.

See the [control measurements](../bench/history/2026_12_22_mapped_equality_endpoints/README.md).
