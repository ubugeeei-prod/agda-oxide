# Reflect the path coordinate under later binders

[Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L655-L671)
asks for a path applied at `~ i` to agree with another path at
`i` inside a filler. Two later binders are in scope.

Use the existing eligibility check for an older point. The path
metavariable may still take only rigid arguments older than the
coordinate. Build the reflected environment by replacing the slot
for `i`, keeping the later binders distinct. Ordinary pattern
inversion checks for escaping variables. Retain the transactional
checks for both endpoints and the original equation.

Unrestricted reflection of arbitrary older expressions remains open.
The next unresolved goal is a path type as the value of a constant
family. [Controls and costs](../bench/history/2026_12_16_inner_path_reflection/README.md)
