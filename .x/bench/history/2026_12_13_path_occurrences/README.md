# Positivity of applied path constructors

Compare a3f70080 and the [corner and positivity changes](../../../decisions/0986_path_occurrences.md)
on that revision, before the concurrent evaluation changes. Use OxCaml
5.4.0+ox development builds on Darwin arm64. The old checker rejects
HAEquivInt.Base. For equal work use a previously accepted higher
constructor with nested path applications from Cubical v0.9.

Run `/usr/bin/time -lp agx check --include <cubical>
<cubical>/Cubical/HITs/S3/Base.agda` in fresh processes with imports.
Discard a warm-up pair and alternate the order of [seven pairs](checks.csv).
Every pair had identical output for ten definitions.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.05 | 0.05 |
| User seconds | 0.04 | 0.04 |
| Peak RSS bytes | 25,067,520 | 25,083,904 |
| Retired instructions | 458,542,611 | 458,584,338 |

Peak RSS rose by 16 KiB and instructions by 0.009%. Both differences
were within the spread of the samples. This short control cannot
resolve small wall time differences.
