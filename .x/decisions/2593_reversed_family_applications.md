# Constant lines at applied rigid types

Cubical Mini's J-refl needs to infer the dual relation for a chain
starting at a value of type `P x (r x)`. Use the same interval
involution as [the path case](2180_reversed_path_types.md). In
`F Γ (~ i) = P x (r x)` the right side may have a rigid head with
eliminations. The existing renamer walks that spine with an inverse
containing only Γ. Any occurrence of the fresh interval or another
out-of-scope variable in a nested argument still blocks assignment.

The regression compares readback at both endpoints and a fresh point
and tests nested escaping arguments. The dependent case where the
right side genuinely varies with the interval remains open.

[Verification](../bench/history/2026_12_19_reversed_family_applications/README.md)
