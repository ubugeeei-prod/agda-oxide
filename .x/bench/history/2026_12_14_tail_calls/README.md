# Natural tail calls at runtime

The [Agda proof](tail_calls.agda) shows that the accumulator returns its
initial value plus the triangular number for every natural input.
It abstracts the runtime budget and machine range checks.
The [driver](tail_calls.ml) computes the sum of 1 through n by a
[tail call](../../../decisions/1191_natural_tail_calls.md). Build with
the pinned OxCaml 5.4.0+ox and Cranelift 0.134.0 on Apple Silicon.
Run `dune exec .x/bench/history/2026_12_14_tail_calls/tail_calls.exe`.
The previous checker at `3681dc1c` refused self references on this path.

Check the source once. Use 16 repetitions of the inputs 1 through 256 in
each batch. Validate every output against n(n + 1)/2 inside the timed
loop. Warm up each sample once. Measure four batches of 4,096 inputs
including fresh result storage. Prepare once before timing for reuse
or once per batch for the fresh case. Alternate the backend order
over [five pairs](runtime.csv). Report median process CPU milliseconds
and OCaml bytes. These figures exclude Rust allocations and mapped pages.

| Backend | Preparation | CPU ms | OCaml bytes |
| --- | --- | ---: | ---: |
| Portable | Fresh | 93.162 | 146,096 |
| Native | Fresh | 9.140 | 193,488 |
| Portable | Reused | 93.275 | 131,568 |
| Native | Reused | 8.043 | 131,248 |

The native body occupied 168 bytes. The speed ratio depends on the
iteration counts. Small single requests may still favor portable execution.

## Nonrecursive control

Run the [existing batch comparison](../2026_12_14_natural_cases/README.md#returning-an-array-of-results)
at [3681dc1c](before.csv) and [with the new lowering](after.csv).
The binaries ran sequentially on a shared host. Each alternates batch
and scalar calls and verifies the same arrays. The table reports the
batch medians. The new implementation fills the result array directly
to keep the recursion failure path out of a per-input closure.

| Backend and preparation | Before ms | After ms | Before OCaml bytes | After OCaml bytes |
| --- | ---: | ---: | ---: | ---: |
| Portable fresh | 10.885 | 10.418 | 2,234,960 | 2,243,664 |
| Portable reused | 21.740 | 20.505 | 4,205,648 | 4,205,648 |
| Native fresh | 12.500 | 11.756 | 2,874,960 | 2,912,848 |
| Native reused | 6.918 | 6.145 | 4,197,456 | 4,197,456 |

The larger admission and emission routines cost 136 extra OCaml bytes
per portable preparation and 592 per native preparation in this control.
Reuse allocations were unchanged. Native scalar calls with a retained
handle rose from 8.982 to 9.354 ms. Treat small timing changes as
observations on the host.
