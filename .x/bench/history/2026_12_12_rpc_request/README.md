# JSON-RPC request decoding

Compare `26dcda41` with the revised `Json_rpc.request` on Apple M2 Max,
macOS arm64 and pinned OxCaml 5.4.0+ox. Use [the probe](measure.patch)
with the [paired framing build procedure](../2026_12_12_rpc_headers/README.md#method)
and the baseline revision above. Both modules link the same JSON library.

## Method

Compare the complete decoded ID, method and parameters, invalid-request
errors and resource exhaustion before timing. The probe enumerates every
sequence of zero to five fields from eleven choices, including repeated
names, wrong types and ignored fields. All 177,156 cases agree. It also
checks five non-object roots and five field combinations at each of
99,999, 100,000 and 100,001 fields.

Direct timings use the same immutable parsed values and consume each
returned record through `Sys.opaque_identity`. The two reply cases start
from an in-memory hover request, parse it, decode the request and serialize
a fixed Unicode reply. The framed case also reads and writes framing and
copies the body from the input. Both cases require identical output bytes.
They exclude channel I/O and editor analysis.

Each batch follows a full major collection. Pair order alternates. The
CSV files retain eleven pairs after two warm-ups, with batch checksums,
elapsed and CPU nanoseconds per call, and allocated bytes per call.
Allocation includes 80 bytes of counter overhead per batch.

## Trials

* [Combining three field searches](combined.csv) reduced hover decoding
  by 30.7% but took 9.4% longer to reject a repeated ID.
* [Filtering by key length](length.csv) reduced hover decoding by 35.0%
  and duplicate ID time by 3.5% against the original baseline.
* [Deferring optional wrappers](deferred.csv) reduced allocation for a
  duplicate ID or a response without a method from 32 to 16 bytes.

## Final results

[Raw samples](samples.csv) include an additional control with extension
names the same length as recognized fields. The table gives column medians.
The oversized case still ends during the initial lookup. Its elapsed time
increased by 0.1%.

| Input | Elapsed before | Elapsed after | CPU change | Allocated bytes before → after |
| --- | ---: | ---: | ---: | ---: |
| Hover | 72.64 ns | 45.89 ns | −36.8% | 96 → 80 |
| Document change | 58.08 ns | 36.03 ns | −38.0% | 80 → 64 |
| Shutdown | 57.15 ns | 33.79 ns | −40.9% | 80 → 64 |
| Exit | 42.73 ns | 24.47 ns | −42.8% | 64 → 48 |
| Reordered fields | 72.41 ns | 46.05 ns | −36.4% | 96 → 80 |
| Large numeric ID | 72.60 ns | 45.91 ns | −36.8% | 96 → 80 |
| Explicit null ID | 56.88 ns | 32.44 ns | −43.0% | 80 → 64 |
| Duplicate decoded ID | 47.89 ns | 45.91 ns | −4.1% | 32 → 16 |
| Duplicate version | 28.49 ns | 28.04 ns | −1.6% | 16 → 16 |
| Response without method | 53.09 ns | 42.76 ns | −19.5% | 32 → 16 |
| Wrong version | 27.60 ns | 25.54 ns | −7.4% | 16 → 16 |
| 253 single-byte extension names | 3.055 µs | 1.184 µs | −61.3% | 80 → 64 |
| 253 similar-length extension names | 3.046 µs | 1.955 µs | −35.8% | 80 → 64 |
| 100,000 fields | 1.172 ms | 0.478 ms | −59.2% | 83 → 67 |
| 100,001 fields rejected | 293.54 µs | 293.86 µs | +0.1% | 18 → 18 |
| Parse and reply | 884.96 ns | 846.04 ns | −4.4% | 1,072 → 1,056 |
| Framed parse and reply | 1,188.06 ns | 1,170.57 ns | −1.6% | 1,528 → 1,512 |
