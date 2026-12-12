# Inferred macro declarations

Run `agx check --include <root> <root>/Cubical/Displayed/Auto.agda`
on Cubical f92da774. Both Darwin arm64 development builds checked
81 definitions. Alternate fresh processes under `/usr/bin/time -lp`
over nine [pairs](checks.csv) after a warm-up pair. Other builds
ran concurrently.

| Median | f339ae3d | [Inferred macros](../../../decisions/0930_inferred_macros.md) |
| --- | ---: | ---: |
| Wall seconds | 0.53 | 0.53 |
| User seconds | 0.51 | 0.51 |
| Peak RSS bytes | 86,507,520 | 86,573,056 |
| Retired instructions | 4,749,743,883 | 4,749,761,676 |

Median peak RSS rose 64 KiB. Wall time was unchanged.
