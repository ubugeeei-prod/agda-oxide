# Runtime strides in a natural series

[Decision 1275](../../../decisions/1275_runtime_stride.md) · [Samples](samples.csv)

Build the [driver](../2026_12_14_tail_calls/tail_calls.ml) with
`dune build .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
Run `--strided --check` before (29079cd7) and after this change. Their
outputs matched byte for byte. For `--runtime-stride --check` use n
instead of 3 as the step. Both backends returned n²(n + 1)/2 for
1 through 256 repeated 16 times.

On Apple M2 Max with OxCaml 5.4.0+ox and Cranelift 0.134.0, run the
same three commands without `--check`, then in reverse order. Each row
gives the median of ten samples of four batches. Fresh includes one
preparation per batch. Reused excludes preparation. Source checking
and Rust allocations are excluded.

| Build | Backend | Preparation | Body bytes | CPU ms | OCaml bytes |
| --- | --- | --- | ---: | ---: | ---: |
| Before | Native | Fresh | 216 | 6.082 | 212848 |
| Before | Native | Reused | 216 | 5.215 | 131248 |
| Before | Portable | Fresh | 0 | 115.944 | 155888 |
| Before | Portable | Reused | 0 | 116.255 | 131760 |
| After | Native | Fresh | 216 | 6.106 | 213424 |
| After | Native | Reused | 216 | 5.209 | 131248 |
| After | Portable | Fresh | 0 | 116.453 | 156464 |
| After | Portable | Reused | 0 | 116.214 | 131760 |
| Runtime | Native | Fresh | 212 | 6.092 | 214928 |
| Runtime | Native | Reused | 212 | 5.256 | 131248 |
| Runtime | Portable | Fresh | 0 | 115.615 | 159312 |
| Runtime | Portable | Reused | 0 | 115.323 | 131760 |

The fixed-stride control allocates 144 more bytes per preparation.
Generated size and reuse allocation were unchanged. Differences in
control CPU medians stayed below 0.5%.

The [CLI tests](../../../../agda-oxide/bin/agx_test.ml) add a first
term of 2. They exercise both addition orders using steps n and
max(0, n − 3). For each, the JIT, linked executable and C caller
matched the expected values from 0 through 4,096. Input 4,097 exhausted
the budget and the largest accepted natural input overflowed. At 4,096
the two expected values are 34,368,135,170 and 34,342,963,202.
