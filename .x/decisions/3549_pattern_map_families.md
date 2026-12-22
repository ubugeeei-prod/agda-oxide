# Keep the family of a map bound by a pair pattern

A dependent binder can name a map by projecting it from a pair.
Quoting the map's type expanded its domain and codomain. The
[selector comparison](3548_projected_list_families.md) could no longer
see the family when checking a value in the codomain.

Use local signature quotation for a projected explicit function in
lossy mode when its domain selects the very same record image as the
first field call. Keep lambda binders on their existing path. Check
the input to the function as before.

Agda 2.8.0 and all four release modes accept the focused case. They
reject a point in the wrong domain and leave the implicit arguments
open without lossy unification. The proof of Proposition 54 iii in
the journal paper now checks at the unchanged budget.

See the [control measurements](../bench/history/2026_12_22_pattern_map_families/README.md).
