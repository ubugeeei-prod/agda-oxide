# Inference of pruned unit indices

Compare 27d660db with the [unit inference change](../../../decisions/0965_pruned_units.md)
in development builds on Darwin arm64, OxCaml 5.4.0+ox. Use
`/usr/bin/time -lp agx check --include <src> <src>/Data/Star/Pointer.agda`
from standard library v2.4. Start fresh processes, discard one warm-up
pair and alternate order across [seven pairs](checks.csv). Both builds
produced identical output for 14 definitions.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| User seconds | 0.03 | 0.03 |
| Peak RSS bytes | 23,920,640 | 23,871,488 |
| Retired instructions | 363,643,352 | 363,533,353 |

Wall and CPU medians were unchanged at this timer resolution.
Peak RSS fell by 48 KiB and instructions by 0.03%. The small control
does not establish a speedup. The environment client now completes
more work.
