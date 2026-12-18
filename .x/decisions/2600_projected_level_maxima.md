# Compare projections inside duplicate level atoms

In Cubical Mini's Meta.Effect.Map.Lawful, a level argument is
`M .adj ℓ`. A maximum built before its arguments settled can retain
two copies. The unequal-length comparison only recognized ordinary
applications in a rigid spine and rejected the projection.

Compare both the field index and projection identifier at each
projection and continue through the entire spine. Keep the original
checks on the receiver and settled arguments, the two inclusion
directions, the bound on the shorter list and the step charge per
elimination. This does not solve any metavariables.

The new regression checks both directions and changes the field,
receiver and argument independently. All 352 unification tests and
the metas, instances and expression suites passed. More general
convertible arguments remain outside this comparison.

[Verification](../bench/history/2026_12_19_projected_level_maxima/README.md)
