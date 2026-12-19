# Compose a universe field at its declared level

Cubical Mini's `n-Type ℓ n` has a level and a natural number as
parameters. In the generalization warning check, accept the second
parameter when its closed named domain matches the record telescope.
The checked record signature already fixes its result universe.
A level in place of the natural index still fails type checking.

The first projection of an eta record may directly return `Set ℓ`.
In the existing record composition rule, follow the projection
telescope past the record parameters and receiver. When the universe
level is a record parameter, project the base and each side and
compose at `lsuc ℓ`. This uses the same constant universe transport
as a type parameter instantiated with a universe. All existing
eligibility checks remain. The walk consumes one parameter per step
and charges the core budget. Later dependent fields still need
their own fillers.

Agda 2.8.0 and the release checker accept the projected box and
reject an image with a different wall at the final endpoint. The
declaration, elaboration and evaluation suites passed. In
`Structures.n-Type` the warning at line 43 and the composition at
line 182 now check. The macro at line 322 still needs restricted
reduction. [Controls](../bench/history/2026_12_19_record_universe_composition/README.md)
record the release comparison.
