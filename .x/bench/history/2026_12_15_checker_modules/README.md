# Checker module split

The baseline is `604d454b3`. Both builds used OxCaml 5.4.0+ox on Darwin
arm64. The CLI checks 24 modules that all first import the same checked
definition, with `--safe --no-libraries` and either one or two jobs.
Every invocation accepts the same modules and prints the same results.

Each workload has 41 pairs, alternating which executable runs first.
Each sample sums child user and system CPU time. The interval is the
95% percentile bootstrap interval for the paired median, using 10,000
resamples.

| Jobs | Baseline median | Split median | Paired median difference | Interval |
| --- | ---: | ---: | ---: | ---: |
| 1 | 29.773 ms | 29.947 ms | +0.519 ms | −1.229 to +1.872 ms |
| 2 | 32.013 ms | 32.905 ms | +0.229 ms | −0.491 to +1.075 ms |

[Raw paired samples](samples.csv)
