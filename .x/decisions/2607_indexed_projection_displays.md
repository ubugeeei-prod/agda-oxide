# Check projection displays that omit indices

In `DISPLAY R.get _ _ x = [ x ]` the first wildcard stands for
the receiver and the second omits an explicit index from the printed
form. The notation on the right names a local helper. Looking only
for an instance-opened copy with the same name misses this case.

Retain the local projection and copy identity checks. For one or two
additional wildcards require a field of the matching explicit arity,
one fresh variable, and a local defined mixfix helper applied to that
variable. Register the edge to the helper in the existing cycle check.
Keep unsupported argument counts undecided. Agda 2.8.0 accepts both
tested wildcard counts and rejects an unbound right-hand variable.

[Measurements](../bench/history/2026_12_19_indexed_projection_displays/README.md)
cover the product notation, both Fin instances, the list instance and
binary tree operations. General patterns on the left remain open.
