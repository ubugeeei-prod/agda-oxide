# Universe ordering and trials split

The baseline is `7252d4150`. Both builds used OxCaml 5.4.0+ox on Darwin
arm64. The normal CLI checks the same `unify_level_order.agda` under
`--safe --no-libraries --jobs 1`. The test executables run all 252
unification cases. The two versions print the same result for each
workload.

Each workload has 25 pairs, alternating which executable runs first.
Each sample sums child user and system CPU time. The interval is the
95% percentile bootstrap interval for the paired median with 10,000
resamples.

| Workload | Baseline median | Split median | Paired median difference | Interval |
| --- | ---: | ---: | ---: | ---: |
| Checked levels | 27.583 ms | 27.652 ms | +0.209 ms | −0.640 to +0.800 ms |
| Native unify suite | 282.235 ms | 291.713 ms | +3.222 ms | −7.422 to +9.417 ms |

[Raw paired samples](samples.csv)
