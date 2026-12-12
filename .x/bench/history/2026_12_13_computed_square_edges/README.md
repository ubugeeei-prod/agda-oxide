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
