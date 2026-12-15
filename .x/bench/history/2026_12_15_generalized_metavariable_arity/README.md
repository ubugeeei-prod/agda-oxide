# Generalized metavariable arity

`ag2o check --jobs 1 --diagnostics compact --eval-mode reference`
checked the pinned `src/Scope/Split.agda` through its normal library
settings. Both executables printed the same receipt with 78 definitions
and empty standard error.

On macOS arm64, 24 alternating process pairs followed one warm-up pair.
The baseline was `c2be4a986` with temporary diagnostics limited to local
definitions named `aux` or `helper`. This workload emitted none of those
diagnostics. The candidate was `4b31ee66d`, which also includes intervening
elaboration changes. The timings describe this comparison without
isolating the effect of the arity change.

| Median | Baseline | Candidate |
| --- | ---: | ---: |
| CPU time | 105.0 ms | 100.9 ms |
| Elapsed time | 109.0 ms | 104.6 ms |

The median paired CPU change was −4.53 ms. [Raw samples](samples.csv)
