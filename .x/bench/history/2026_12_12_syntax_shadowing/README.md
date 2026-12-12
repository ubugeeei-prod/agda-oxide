# Syntax binder shadowing

Compare the pinned development builds on Darwin arm64 before and after
[the operator change](../../../decisions/0859_syntax_shadowing.md), starting
with the checker at `c8db9b29`. Repeat the [named binder control](../2026_12_12_notation_patterns/README.md)
using its input, flags, 12 paths, one warm-up pair and nine alternating pairs.
All pairs produced identical output. The [samples](samples.csv) give these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.04 | 0.03 | 20,742,144 | 423,690,543 |
| After | 0.04 | 0.03 | 20,742,144 | 423,974,577 |

Retired instructions rose 0.07% on the ordinary path. With the change,
a single successful check of Cubes.Subtypes took 14.70 seconds and
100,253,696 bytes peak RSS under `/usr/bin/time -lp`. The old build
stopped at the parse error so its duration is not comparable.
