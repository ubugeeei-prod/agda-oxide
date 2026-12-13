# Calling a recursive function through a helper

Run the [tail call driver](../2026_12_14_tail_calls/tail_calls.ml)
on Apple Silicon with OxCaml 5.4.0+ox and Cranelift 0.134.0.
Compare `--resume` on 4551fb3c and with [unconditional helper calls](../../../decisions/1223_unconditional_helpers.md).
The new `--wrapped` version delegates `sum 0 k` to `series k` before
adding the original input. All three compute the same triangular numbers
using the same number of steps. The old version rejected the wrapper.

Use the [same protocol](../2026_12_14_loop_result/README.md) with
four batches of 4,096 values per sample. Each batch checks every result.
The table gives median process CPU milliseconds and OCaml bytes across
five samples on a shared host. The three processes ran in the order
before, wrapped and after. Each alternates the backend order.

| Backend | Preparation | [Before](before.csv) | [After](after.csv) | [Wrapped](wrapped.csv) |
| --- | --- | ---: | ---: | ---: |
| Portable | Fresh | 73.378 / 150,864 | 73.634 / 150,800 | 73.515 / 152,272 |
| Portable | Reused | 73.246 / 131,664 | 73.912 / 131,664 | 73.545 / 131,664 |
| Native | Fresh | 8.309 / 210,064 | 8.116 / 210,000 | 8.047 / 211,472 |
| Native | Reused | 7.306 / 131,248 | 7.294 / 131,248 | 7.268 / 131,248 |

The native body occupied 228 bytes in all three runs. The direct form
saved 16 OCaml bytes per preparation. The wrapper cost 368 bytes more
per preparation than the new direct form, with identical allocations
on reuse. Portable reuse time rose 0.91% for the direct form. The
timing differences are too small to claim a speedup.
