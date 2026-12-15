# Overloaded constructor instance constraints

Compare the instance-trial change with `55fa3e4a1` using the pinned
OxCaml and Dune on macOS arm64. Each invocation ran `ag2o check
--no-libraries --safe --jobs 1 --diagnostics compact --eval-mode reference`
on the colocated `instances.agda` source. Each build printed the same
receipt of 72 definitions and empty standard error.

Each round used one warm-up pair and 24 alternating process pairs.
The final candidate skips constructor constraint collection when the
only pending checks are lambdas, record expressions, or projections.
The host load differed between the two rounds.

| Round | Baseline CPU median | Candidate CPU median | Median paired CPU change | Baseline elapsed median | Candidate elapsed median |
| --- | ---: | ---: | ---: | ---: | ---: |
| Initial | 42.2 ms | 43.0 ms | +1.04 ms | 46.0 ms | 46.6 ms |
| Final | 32.0 ms | 32.8 ms | +0.18 ms | 34.6 ms | 34.9 ms |

[Initial samples](initial_samples.csv) · [Final samples](samples.csv)
