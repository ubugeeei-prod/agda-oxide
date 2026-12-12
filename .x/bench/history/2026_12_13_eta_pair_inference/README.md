# Inference through record projections

Compare pinned development builds before (`872b5da8`) and after
[the change](../../../decisions/1000_projected_arguments.md)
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
| Wall seconds | 0.16 | 0.17 | 0.22 | 0.22 |
| User seconds | 0.15 | 0.15 | 0.21 | 0.21 |
| Maximum RSS in bytes | 41,435,136 | 41,418,752 | 49,987,584 | 50,036,736 |
| Retired instructions | 1,365,971,559 | 1,366,588,397 | 1,866,272,601 | 1,866,241,517 |

Stream took 10 ms longer at the timer resolution, with 0.05% more
instructions and 16 KiB less RSS. HLevels used 48 KiB more RSS and
about the same instructions. Keep the change for correctness. Discrete
and Lex both failed early before the change.
