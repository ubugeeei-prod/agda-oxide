# Checking with-clause bodies in their own context

Compare `6968202b` with the [with-clause context change](../../../decisions/1351_clause_bodies_in_their_own_context.md)
on macOS arm64 with the pinned OxCaml compiler. Both executables check
`Data.List.Properties` and `Function.Bundles` from the pinned standard
library with `check --jobs 1` in a single process. The output is identical
and reports 1,720 and 1,021 definitions.

Hyperfine used three warmup runs and 13 measured processes per executable.

| Median | Before | After |
| --- | ---: | ---: |
| Wall time | 384.4 ms | 391.5 ms |
| Retired instructions | 6.3712 billion | 6.3724 billion |
| Peak RSS | 141.03 MiB | 140.94 MiB |
