# 3069. Infer both endpoints of a split pair of indexed witnesses

A nested constructor can fix the leading component of an eta pair
while two later witnesses refer back to the first two free projections.
Pass those projections, the intermediate fields and the exact remaining
tail. Require both projected indices, bound arguments and the original
projection paths. Limit the decomposition to eight fields and keep the
ordinary spine on other shapes.

Can equality elimination also expose the later free components? See the
[measurements](../bench/history/2026_12_21_paired_endpoint_witnesses/README.md).
