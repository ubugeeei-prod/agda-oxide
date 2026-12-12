# Rebuild enclosing points at a path boundary

Cubical.Functions.Logic at f92da774 matches an inner truncation under a
sum injection and an outer truncation. Its recursive calls keep both
outer constructors. The previous raw endpoint substitution would lose
them.

Allow a path split inside the most recently exposed constructor argument
when the field occurs in that value. Require fresh variable endpoints
and no outstanding face. Refine the entire environment at each end of
the interval. Drop the newly bound fields and interval before selecting
the [owner arguments](0886_nested_owner_arguments.md). Use the same
operation for a [square](0902_recursive_square_splits.md), one coordinate
at a time. Keep the special evaluation of direct constructor endpoints.

Agda 2.8.0 with double checking and agx accept the join example and
its computation in the interior. Both reject a repeated left endpoint
and recursion on the whole scrutinee. Logic checks 55 definitions
in all four evaluation modes and passes Agda under the library flags.
[Measurements](../bench/history/2026_12_13_square_split_faces/README.md#a-path-inside-a-point).
