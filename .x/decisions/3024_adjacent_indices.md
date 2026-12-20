# 3024. Retain the free fields after two consecutive index splits

After the [first singleton](3019_indexed_pair_tails.md), the next
split fixes two adjacent heads and their witnesses. Count the leading
indices before the first free field. Require a matching number of
witnesses after the free fields. Validate all constructor arguments,
all intervening projections and the final suffix before using any
part of the decomposition. Preserve the eight-projection bound.

Can the final result constructor infer its indices after matching
the four equalities in the free suffix? See the
[measurements](../bench/history/2026_12_21_adjacent_indices/README.md).
