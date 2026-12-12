# Recovering generalized fields

Both development builds on Darwin arm64 checked the same 89 definitions
with `agx check --include <root> <root>/Cubical/Algebra/Group/Base.agda`
at Cubical f92da774. Alternate fresh processes under `/usr/bin/time -lp`
after one warm-up pair. The [nine measured pairs](checks.csv) overlapped
some correctness checks. MorphismProperties fails on the baseline and
is excluded from this comparison.

| Median | 10bdd8e9 | [Generalized fields](../../../decisions/0947_generalized_fields.md) |
| --- | ---: | ---: |
| Wall seconds | 0.90 | 0.90 |
| User seconds | 0.86 | 0.86 |
| Peak RSS bytes | 157,007,872 | 156,991,488 |
| Retired instructions | 8,429,497,837 | 8,429,321,054 |

Median instructions fell 0.002% and peak RSS fell 16 KiB. The wall
time measurements show no speedup.
