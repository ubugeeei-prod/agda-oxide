# Transport under nested arrows

Compare pinned development builds before (`691dce40`) and after
[the change](../../../decisions/1001_nested_arrow_levels.md)
on Darwin arm64. Alternate fresh processes under `/usr/bin/time -lp`,
discard one warm-up pair per root and compare stdout in each pair.
Other work ran concurrently.

```sh
d=.x/fixtures/git/cubical
agx check --include "$d" "$d/Cubical/Codata/Stream/Properties.agda"
agx check --include "$d" "$d/Cubical/Foundations/HLevels.agda"
```

| Median of seven pairs | [Stream](stream.csv) before | After | [HLevels](hlevels.csv) before | After |
| --- | ---: | ---: | ---: | ---: |
| Definitions | 64 | 64 | 195 | 195 |
| Wall seconds | 0.16 | 0.16 | 0.22 | 0.22 |
| User seconds | 0.15 | 0.15 | 0.21 | 0.21 |
| Maximum RSS in bytes | 41,336,832 | 41,254,912 | 49,889,280 | 49,922,048 |
| Retired instructions | 1,367,034,036 | 1,367,448,006 | 1,866,774,113 | 1,869,035,458 |

Retired instructions rose 0.03% on Stream and 0.12% on HLevels.
Maximum RSS fell 80 KiB and rose 32 KiB respectively. The median
wall and user times were unchanged. Keep the change for correctness.
