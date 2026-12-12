# Computed square edges

Repeat the [ObserveElim protocol](../2026_12_13_square_split_faces/README.md#a-path-inside-a-point)
using the development build at d895efd9 and after accepting computed
edges. Alternate nine measured pairs after a warm-up pair, with other
builds running concurrently. Both check the same seven definitions with
identical output. This control exercises declaration checking in the
imports. It excludes the newly accepted declaration.

| Median of [nine pairs](declaration.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.51 | 0.51 |
| User CPU seconds | 0.50 | 0.49 |
| Peak RSS bytes | 79,593,472 | 79,462,400 |
| Retired instructions | 4,539,982,720 | 4,540,050,972 |

The instruction difference is below 0.01%. The CPU change is one timer tick.

## Elimination

Repeat the paired comparison at 2b5bfbb9 and after
[recursive cube splits](../../../decisions/0910_recursive_cube_splits.md)
with ObserveDelta from [the declaration check](../../../decisions/0909_computed_square_edges.md).
The output matches on all 12 definitions.

| Median of [nine pairs](split.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.47 | 0.47 |
| User CPU seconds | 0.45 | 0.45 |
| Peak RSS bytes | 79,216,640 | 79,151,104 |
| Retired instructions | 4,232,454,125 | 4,184,430,927 |

The call scan reuses the first inline expansion. Instruction count fell
1.13% on this input, with no measured median wall change.
