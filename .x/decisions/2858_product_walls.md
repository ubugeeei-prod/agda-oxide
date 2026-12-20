# 2858. Compose inductive products across opposite faces

The windingTorus example projects an inductive pair after composition.
Follow Agda 2.8.0's [compData](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/TypeChecking/Primitive/Cubical.hs#L642-L676).
Check the base and each restricted wall for the same constructor
before composing the corresponding fields.

Limit this rule to one constructor with two relevant fields drawn
directly from the parameters, a result repeating those parameters,
and independent closed data types where constant transport computes.
Require a variable and its complement. Share the [environment
specialization](2856_klein_winding.md) with universe composition.
General systems and dependent fields remain open. See the
[measurements](../bench/history/2026_12_20_cubical_product_walls/README.md).
