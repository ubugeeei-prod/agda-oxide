# Check iterated paths between constructor fields

Extend [the square check](0824_square_constructors.md) to the homogeneous
paths used by the groupoid and 2-groupoid truncations. Open each path
family at a fresh interval. If the result is another path, require it to
be independent of the new interval and check both pairs of endpoints
against the original constructor field range. Fresh intervals never
count as fields. The innermost target must be the datatype at its
declared parameters. Field types still go through positivity and
universe checking. Keep dependent higher boundaries and splits that
would need more than one pair of faces unsupported.

Both pinned base modules check three definitions in all four evaluator
modes and import in Agda 2.8.0. The standalone cube's six faces and the
fourth interval's final boundary compute in both checkers, including
upstream double checking. Both reject incorrect third and fourth
boundaries, a changed datatype parameter, a foreign target, a negative
field occurrence and an incomplete eliminator. The declarations alone
do not provide general higher inductive elimination.

[Measurements](../bench/history/2026_12_12_higher_paths/README.md)
compare earlier path shapes under identical workload and output.
