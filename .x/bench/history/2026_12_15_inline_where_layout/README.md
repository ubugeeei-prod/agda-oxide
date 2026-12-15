# Inline where layout

Compare `14f497624` and the same checkout plus the where parser change
using the pinned OxCaml and Dune on macOS arm64. Each invocation ran
`ag2o check --no-libraries --safe --jobs 1 --diagnostics compact
--eval-mode reference` on the colocated `instances.agda` source. Both
executables printed an identical receipt of 72 definitions and empty
standard error.

Twenty-four alternating process pairs followed one warm-up pair.

| Median | Baseline | Candidate |
| --- | ---: | ---: |
| CPU time | 34.0 ms | 34.6 ms |
| Elapsed time | 36.0 ms | 38.2 ms |

The median paired CPU change was +0.55 ms. [Raw samples](samples.csv)
