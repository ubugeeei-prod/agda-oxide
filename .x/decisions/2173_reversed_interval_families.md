# Infer a constant line over a reversed fresh interval

[Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L340-L350)
specializes a general duality combinator to paths. Instance search
leaves a family meta with three equations, two at endpoints and one
of the form `F Γ (~ i) = A` where `A` belongs to the prefix Γ.

Agda 2.8.0 [inverts a negated variable](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/MetaVars.hs#L1722-L1725)
using the definitional involution of interval negation. Implement the
constant case after ordinary pattern inversion fails. Require a bare
variable from the identity prefix, a final application of primitive
negation to the newest variable, and no overlap of that variable with
the prefix. The equation holds for a fresh variable, so replacing it
by its negation yields `F Γ i = A`. Install the projection through the
usual solution trail and keep endpoint checks.

Leave frozen or kept metas, operand capture, rewriting, nonidentity
prefixes and dependent right sides to the existing rules. A meet or
a single endpoint cannot determine the line by this argument.

[Controls and costs](../bench/history/2026_12_16_reversed_interval_families/README.md)
