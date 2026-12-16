# Infer a constant path type over a reversed interval

In [Cubical Mini](https://github.com/cmcmA20/cubical-mini/blob/fba95bc9622375fa5920851f13e7492f1adaf36e/src/Foundations/Base.agda#L673-L682)
an instance argument leaves `F Γ (~ i) = PathP ℓ B x y` with the
fresh interval variable absent from the path type. As with a bare
carrier, interval negation is an involution. Only a family constant
in that coordinate can satisfy this equation.

Keep the identity-prefix check. Build a local inverse for those slots
alone and use the standard renamer for the proposed solution, allowing
one extra binder in the result. The inverse omits the interval slot,
so the renamer rejects any dependency on it under the family, level or
endpoints. It also performs the usual occurs check. Retain the checks
on the original metavariable, operand capture and active rewriting.

This extends only the constant case to the registered path type.
Inverting arbitrary dependent expressions remains open.
[Original, mutations and equal-output comparisons](../bench/history/2026_12_16_reversed_path_types/README.md)
