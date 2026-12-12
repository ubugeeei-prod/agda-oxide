# Inference of path family domains

Repeat the [paired control procedure](../2026_12_13_computed_square_edges/README.md)
at 849ba0cd and after [postponing path families](../../../decisions/0911_path_family_domains.md)
with ObserveGpd from [the cube check](../../../decisions/0910_recursive_cube_splits.md).
All checks agree on the same 14 definitions. Each build uses the
development profile on Darwin arm64 with the pinned OxCaml compiler.

| Median of [nine alternating pairs](checks.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.49 | 0.49 |
| User CPU seconds | 0.47 | 0.46 |
| Peak RSS bytes | 79,511,552 | 79,429,632 |
| Retired instructions | 4,316,705,139 | 4,317,864,700 |

Instructions rose by 0.03%. The CPU difference is one timer tick.
