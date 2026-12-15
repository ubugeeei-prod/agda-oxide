# Refined eta pair arguments

Compare `1d37938d8` with and without retaining and inverting refined
eta pairs, using pinned OxCaml and Dune on macOS arm64. Both executables
checked the original `src/Scope/In.agda` using its pinned package
dependencies and `--jobs 1 --diagnostics compact --eval-mode reference`.
Both printed the same receipt for 52 definitions and empty standard
error.

Twenty-four alternating process pairs followed one warm-up pair.
The candidate was measured before extracting the shared arithmetic
for nested field positions.

| Median | Baseline | Candidate |
| --- | ---: | ---: |
| CPU time | 99.2 ms | 99.9 ms |
| Elapsed time | 102.0 ms | 102.3 ms |

Median paired CPU change was −0.48 ms. [Raw samples](samples.csv)
