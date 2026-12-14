# Checking local where clauses under their own patterns

Compare `c1b68547` with the [clause context fix](../../../decisions/1350_local_where_clause_context.md)
using the pinned OxCaml toolchain on macOS arm64. Run both binaries with
`check --jobs 1 --diagnostics compact --include <stdlib>/src` on
`Data.Nat.Properties` and `Function.Bundles` in one invocation. Both emit
identical output, reporting 2,099 and 1,021 definitions respectively.
The full pinned standard-library corpus accepted 1,187 of 1,187 modules
on both binaries. Its per-module JSON reports were byte-for-byte identical.

Hyperfine discarded three warmups and measured 15 processes per binary
while native verification was running. Wall-clock measurements had wide
ranges (300–861 ms before and 267–666 ms after).

| Median | Before | After |
| --- | ---: | ---: |
| Wall time | 362 ms | 402 ms |
| Retired instructions | 3.838 billion | 3.851 billion |
| Peak RSS | 95.3 MiB | 95.6 MiB |
