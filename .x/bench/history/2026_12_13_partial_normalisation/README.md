# Normalising partial definitions

Run `agx check --include <root> <root>/Cubical/Algebra/Semigroup/Base.agda`
on Cubical f92da774 using development builds on Darwin arm64. Both
binaries checked the same 81 definitions. Alternate fresh processes
under `/usr/bin/time -lp` after a warm-up pair. Other checks ran
concurrently. Monoid.Base only checks with the new build and is
excluded from the [nine pairs](checks.csv).

| Median | 0d492212 | [Partial definitions](../../../decisions/0944_partial_normalisation.md) |
| --- | ---: | ---: |
| Wall seconds | 0.85 | 0.85 |
| User seconds | 0.82 | 0.82 |
| Peak RSS bytes | 152,616,960 | 152,453,120 |
| Retired instructions | 7,710,373,450 | 7,710,831,714 |

Instructions rose 0.006% and peak RSS fell 160 KiB. The wall clock
measurement showed no change at this resolution.
