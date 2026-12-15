# Compare the computed endpoints of square edges

The [reduced TestDelta constructor](../bench/history/2026_12_13_package_coverage_1d6cf44e/README.md#reduced-constructor-case)
has an earlier edge `ε a b p` and a computed edge `cong η p`.
Both run from `η a` to `η b`. Their values at a fresh interval
position can differ.

[SquareEdges](../../agda-oxide/semantics/elab/datatypes/datatypes.agda) models
each edge by its declared endpoints, its action on positions and
evidence that it computes those endpoints. Both edges inhabit the
same family at fixed parameters. Comparing their endpoints with the
shared pair is necessary and sufficient for the two orders of boundary
reduction to agree. Away from a corner the orders use the same edge
or the same interior value.

The model derives the computation at `i1` for arbitrary `j`, permits
repeating the earlier edge and proves that reversing the congruence
edge preserves agreement exactly when the images of the endpoints
coincide. A finite example with distinct endpoints rules out agreement
after reversal.

Agda 2.8.0 with double checking and all four safe agx evaluation modes
checked the specification. The model assumes the edge typing and
computation laws. It does not verify conversion or establish which
edge expressions the implementation admits. Matching against a square
still requires [whole face checks](0895_square_split_faces.md).
