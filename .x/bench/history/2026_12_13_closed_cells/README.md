# Closed cells with constant faces

Compare 7104066c and the [closed cell change](../../../decisions/0982_closed_cells.md)
on Darwin arm64 with OxCaml 5.4.0+ox development builds. The baseline
rejects both new examples, so time a previously accepted recursive
cube through the same checker. Use a fresh process with imports for
each run of `/usr/bin/time -lp agx check --include <cubical>
<cubical>/Cubical/HITs/GroupoidTruncation/Properties.agda` on Cubical
v0.9. Both builds checked 12 definitions with identical output in
every pair. Discard a warm-up pair and alternate order over
[seven pairs](checks.csv). The reduced examples ran concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.22 | 0.22 |
| User seconds | 0.21 | 0.21 |
| Peak RSS bytes | 49,725,440 | 49,856,512 |
| Retired instructions | 1,944,280,534 | 1,945,925,692 |

Median peak RSS increased by 128 KiB and retired instructions by
0.085%. Neither time changed at the measurement resolution.
