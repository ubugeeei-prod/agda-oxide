# Nested eta sibling refinements

Compare pinned OxCaml and Dune builds of `28434c186` with and without
the nested projection refinement on macOS arm64. The normal CLI checked
the pinned `src/Scope/In.agda` with its original package settings and
`--jobs 1 --diagnostics compact --eval-mode reference`. Each executable
printed the same receipt of 52 definitions and empty standard error.

Twenty-four alternating process pairs followed one warm-up pair.

| Median | Baseline | Candidate |
| --- | ---: | ---: |
| CPU time | 92.6 ms | 92.7 ms |
| Elapsed time | 94.9 ms | 94.9 ms |

The median paired CPU change was −0.29 ms. [Raw samples](samples.csv)
