## Locating the slow declaration in agda-unimath

The pinned source at `6ccc9c784201eb7c07f0cdc4eb646d20c5d36817` repeatedly
brings `foundation.truncations` into scope in independent project checks.
To locate the cost, copy the original `.agda-lib` into an empty scratch
project and copy the given prefix of `src/foundation/truncations.lagda.md`
under that project at the same relative path. End an open Markdown code
block with a closing fence. Keep all imports untouched and pass the full
pinned agda-unimath source directory to `--include`.

[One observation per cut](prefixes.tsv) on ag2o691 used a fresh process
and `check --jobs 1 --diagnostics compact` at default limits. Elapsed
times include process startup and the `rtk proxy` wrapper on a shared
host. The cut after line 503 checked 66 definitions in 3.607 s. Including
`refl-effectiveness-trunc` through line 508 checked 67 in 14.256 s.
A two-second sampling profile of the latter during the slow declaration
showed termination checking expanding the remaining type through
`Eval.quote_shared`. These diagnostics locate a candidate for optimization.
The truncated inputs never contribute to project coverage.
