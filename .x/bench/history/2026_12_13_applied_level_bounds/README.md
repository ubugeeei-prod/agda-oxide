# Applied level bounds

Both Darwin arm64 development builds checked the same 82 definitions of
Cubical f92da774 with `agx check --include <root> <root>/Cubical/Displayed/Record.agda`.
Alternate fresh processes under `/usr/bin/time -lp` after a warm-up pair
over [nine pairs](checks.csv). Other checks ran concurrently.
Semigroup.Base fails with the earlier build and is excluded from this
timing comparison.

| Median | 2575390b | [Applied bounds](../../../decisions/0937_applied_level_bounds.md) |
| --- | ---: | ---: |
| Wall seconds | 0.77 | 0.76 |
| User seconds | 0.74 | 0.74 |
| Peak RSS bytes | 147,226,624 | 147,308,544 |
| Retired instructions | 7,032,655,332 | 7,034,453,643 |

Median peak RSS rose 80 KiB. Instructions rose 0.026% and wall time
fell 10 ms.
