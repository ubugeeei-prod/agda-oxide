# Checking faces after local definitions

Compare pinned development builds before (`e04b0b29`) and after
[the change](../../../decisions/1003_late_face_checks.md)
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
| User seconds | 0.15 | 0.15 | 0.20 | 0.20 |
| Maximum RSS in bytes | 41,271,296 | 41,271,296 | 49,872,896 | 49,823,744 |
| Retired instructions | 1,366,828,031 | 1,366,458,154 | 1,869,768,999 | 1,869,790,150 |

The median elapsed and user times were unchanged. Stream used 0.03%
fewer instructions with unchanged RSS. HLevels used 48 KiB less RSS
and 0.001% more instructions. Extend used to fail early and cannot
serve as a timing control.
