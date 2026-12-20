# Refine a shared index in two captured pairs

Graded Type Theory's interval equality proof matches two equalities inside
successive pattern lambdas. After matching the first, both captured pairs
still have separate second components. When the next equality relates
their second indices, refine the later slot from the earlier one. Require
matching canonical projections, compatible parent and field types, relevant
binders and no dependency through the replacement. Keep the final fields
independent.

Agda 2.8 with double checking and the native checker accepted both equation
orientations with a unit tail. Both rejected a natural number tail and a
repeated equation under `--without-K`. The focused release suites passed,
including 88 index cases. The pinned interval implementation now reaches
the implicit argument of `cong` on line 105. It remains outside the count.

See the [control measurements](../bench/history/2026_12_20_nested_pair_indices/README.md).
