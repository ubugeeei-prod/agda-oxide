# Open transport levels

Compare the pinned development binary at `c1f43862` (unchanged through
`62e743f8`) with [separate open levels](../../../decisions/0999_open_transport_levels.md)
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
| Maximum RSS in bytes | 40,878,080 | 41,385,984 | 49,954,816 | 50,020,352 |
| Retired instructions | 1,364,178,089 | 1,365,733,593 | 1,870,312,293 | 1,868,354,621 |

Stream took 0.11% more instructions and 496 KiB more RSS. HLevels took
0.10% fewer instructions and 64 KiB more RSS. Keep this for correctness.
Parameterized previously failed early and cannot serve as a timing control.
