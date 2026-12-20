# 3077. Keep copied pair indices under new binders

The [two copied indices](3072_copied_pair_indices.md) can precede
proof slots defined by case refinement. Only decompose the pair if
no newer variable is bound. Charge each skipped definition and stop
at the first bound slot. This retains the entire pair when checking
an implicit function under newly inserted arguments.

Can the checker report the upstream hiding mismatch directly? See the
[measurements](../bench/history/2026_12_21_copied_indices_under_binders/README.md).
