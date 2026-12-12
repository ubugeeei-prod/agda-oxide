# Refining the first field of a decision

Compare 5618fdd2 with the [field refinement](../../../decisions/0969_first_field_constructor.md)
on Darwin arm64, using OxCaml 5.4.0+ox development builds. The old
checker stopped at Data.List.Countdown line 71. For equal work, copy
the v2.4 source to `countprobe.agda`, rename the module to `countprobe`
and replace the wildcard in `_ | refl` on lines 71 and 74 with
`_ because _`. This exposes the constructor in both builds. Keep the
original source for acceptance measurements.

Time fresh processes with `/usr/bin/time -lp agx check --include <src>
--include <dir> <dir>/countprobe.agda`. Discard a warm-up pair and
alternate order for [seven measured pairs](checks.csv). Both builds
printed identical results for 85 definitions.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.49 | 0.49 |
| User seconds | 0.45 | 0.45 |
| Peak RSS bytes | 110,592,000 | 110,510,080 |
| Retired instructions | 4,097,855,081 | 4,098,346,230 |

Median instructions rose 0.012%. Peak RSS fell by 80 KiB. Neither
change exceeded the spread among runs of the same executable.
