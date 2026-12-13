# Computing triangular numbers with primitive recursion

The [driver](../2026_12_14_tail_calls/tail_calls.ml) computes the sum of
1 through n with an accumulator or by adding n to the previous sum.
The [earlier implementation](tail_before.csv) at `492f615b` accepts
only the accumulator. Compare its [current results](tail_after.csv)
with the same computation by [primitive recursion](primitive.csv).

```sh
dune exec .x/bench/history/2026_12_14_tail_calls/tail_calls.exe
dune exec .x/bench/history/2026_12_14_tail_calls/tail_calls.exe -- --primitive
```

On Apple Silicon with OxCaml 5.4.0+ox and Cranelift 0.134.0, run the
three binaries or modes in table order. Each checks its source once.
Alternate backend order over five pairs. After warmup, time four batches
of 4,096 inputs each, cycling through 1 to 256 sixteen times per batch.
Verify every result against n(n + 1)/2. Prepare once per batch or reuse
one prepared function across batches. Report medians of process CPU
milliseconds and OCaml bytes including result storage. These figures
exclude Rust allocations and executable mappings.

| Backend | Preparation | Tail before (ms / bytes) | Tail after (ms / bytes) | Primitive (ms / bytes) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 90.588 / 146,096 | 90.577 / 147,024 | 108.654 / 144,464 |
| Portable | Reused | 90.367 / 131,568 | 90.101 / 131,568 | 108.832 / 131,664 |
| Native | Fresh | 9.130 / 193,488 | 8.951 / 194,416 | 8.169 / 196,368 |
| Native | Reused | 8.033 / 131,248 | 8.019 / 131,248 | 7.305 / 131,248 |

The existing tail loop still uses 168 native bytes and costs 232 more
OCaml bytes per preparation. Reuse allocations stayed constant. The
primitive loop uses 172 native bytes. On this workload the portable
interpreter spends more time updating three registers than it does
updating two for the accumulator. Native timings favored the primitive
loop in this run. The shared host and the single input distribution
limit comparisons.
