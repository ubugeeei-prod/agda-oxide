# Pattern lambdas below constructor patterns

Compare `31fa33d2` with the [pattern-lambda clause fix](../../../decisions/1351_clause_bodies_in_their_own_context.md)
on macOS arm64 with the pinned OxCaml compiler. Both executables check
`Data.Nat.Properties` and `Function.Bundles` from the pinned standard library
in one process with `check --jobs 1`. The check reports the same definitions
and diagnostics before and after the change.
The fixed checker also accepts all 1,187 modules of the pinned standard
library.

Hyperfine used three warmup runs and 13 measured processes per executable.

| Median | Before | After |
| --- | ---: | ---: |
| Wall time | 229.94 ms | 230.73 ms |
| Retired instructions | 3.8232 billion | 3.8228 billion |
| Peak RSS | 94.94 MiB | 94.89 MiB |
