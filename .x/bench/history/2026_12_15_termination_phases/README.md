# Termination phase split

The baseline is `ed7cfe5d5` and the candidate is its termination phase
split. Both builds used OxCaml 5.4.0+ox on Darwin arm64. The CLI checked
the same original `termination.agda` with `check --safe --jobs 1
--no-libraries`. It returned exit 0 and the same output with 270 checked
definitions. The native suite ran the same 64 named cases before and after
the split, including its 1,500 pinned Agda verdicts.

The measurements use 25 pairs per workload, alternating which executable
runs first, and sum child user and system CPU time. Intervals are 95%
percentile bootstrap intervals for the paired median with 10,000 resamples.

| Workload | Baseline median | Split median | Paired median difference | Interval |
| --- | ---: | ---: | ---: | ---: |
| Checked proof | 22.956 ms | 23.122 ms | −0.088 ms | −0.587 to +0.848 ms |
| Native suite | 765.852 ms | 782.600 ms | −0.091 ms | −7.452 to +8.402 ms |

[Raw paired samples](samples.csv)
