# Glue application views

The baseline is `51eda6bee`, which already supplies the four-argument
view. Both builds use OxCaml 5.4.0+ox on Darwin arm64. The direct-path
workload repeats the first direct path observation from the JIT Glue
tests 131,072 times in the same environment. It clears the plan before
each observation. The paired workload uses the existing
[`pair_cost` fixture](../2026_12_15_glue_dispatch/pair_cost.ml) with
`both 4`, which opens both sides and changes the fresh point.

Each workload has 11 pairs in alternating execution order. Each sample
sums child user and system CPU time. The 95% bootstrap intervals use
10,000 resamples of the paired differences. Before comparing timings,
each run checks the result checksum, remaining fuel, and depth.

| Workload | Allocated bytes in each build | Baseline median | Candidate median | Paired difference | Interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct path | 384,827,632 | 153.025 ms | 152.204 ms | +0.081 ms | −2.927 to +3.635 ms |
| Paired openings | 808,466,824 | 215.994 ms | 216.292 ms | +0.154 ms | −3.143 to +1.511 ms |

[Raw paired samples](samples.csv)
