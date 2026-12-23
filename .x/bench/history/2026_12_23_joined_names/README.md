# Opening modules by joining their names

Release builds of `6b2157b0b` before and after the
[change](../../../decisions/3804_joined_names.md), on a 32-vCPU testbox.

## Scaling

The lower CPU time of two runs, alternating between the builds.

| Workload | Before | After |
| --- | ---: | ---: |
| 1,000 modules, each re-exporting the one before | 0.21 s, 100 MB | 0.05 s, 71 MB |
| 80 modules that open one large module | 0.03 s | 0.00 s |

## Corpus

Callgrind instruction counts of 24 files drawn at random from those that finish
within three seconds: 241,133 M → 238,961 M (−0.90%), a geometric mean of
−1.05%. The files range from −4.58% to +0.18%, and 23 of the 24 need fewer.

A paired run gave no difference in output on any file that finished under both
builds.
