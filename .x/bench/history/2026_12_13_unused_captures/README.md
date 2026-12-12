# Propagating unused arguments through one alias

Compare e8cb731e and the [alias change](../../../decisions/0968_unused_captures.md)
on Darwin arm64 with OxCaml 5.4.0+ox development builds. Time fresh
processes using `/usr/bin/time -lp agx check --include <src> <src>/Data/List/Properties.agda`
in standard library v2.4. Both versions checked all 1,720 definitions
with identical output. Discard one warm-up pair, then alternate order
in [seven measured pairs](checks.csv).

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.62 | 0.62 |
| User seconds | 0.59 | 0.59 |
| Peak RSS bytes | 131,678,208 | 132,169,728 |
| Retired instructions | 5,421,130,997 | 5,436,272,510 |

Median instructions rose 0.28% and peak RSS rose 480 KiB. The timer
showed no median difference. The added inspection prevents a false
acceptance as well as letting the dependent scan proof check.
