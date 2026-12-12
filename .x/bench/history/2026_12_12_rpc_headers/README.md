# JSON-RPC framing with bounded line storage

Compare `e191a10f` and the revised framing functions in one native process
on Apple M2 Max, macOS arm64, pinned OxCaml 5.4.0+ox.

## Method

Apply [the probe](measure.patch) at the workspace root. Copy the
baseline `lib/json_rpc/json_rpc.ml` and `json_rpc.mli` to
`.tools/baseline.ml` and `.tools/baseline.mli` and the revised files to
`.tools/candidate.ml` and `.tools/candidate.mli`. Build the workspace
UTF-8 and JSON libraries in the Dune release profile. Compile the
interfaces, implementations and probe with `ocamlopt.opt -w -40 -g
-no-alias-deps -O3 -zero-alloc-check all -alert @unsafe_multidomain`,
including `+unix`, `.tools` and the Dune byte and native object directories
for UTF-8 and JSON. Link `unix.cmxa`, `utf8.cmxa`, `json.cmxa`,
`baseline.cmx`, `candidate.cmx` and `measure.ml` in that order.

The probe compares results, precise errors and the number of bytes consumed.
It checks every truncation and every single-byte substitution in three
representative frames, both sides of the header limits, and 20,000 seeded
integer lengths with one random byte substitution each. Outgoing headers
must agree byte for byte. Timing excludes these checks. The byte callback
reads immutable input from memory. Each operation includes all frame-local
scratch and fresh output. The hover workload reads the frame, parses the
request, constructs a fixed Unicode reply and serializes and frames it.
The replies must match. The workload excludes file I/O and editor analysis.

Each pair alternates which implementation runs first. A full major collection
precedes each batch. Two warm-up pairs precede eleven recorded pairs.
The CSV files contain nanoseconds and allocated bytes per call, including
amortized counter overhead. The last column is a checksum shared by each
pair. For outgoing headers the input sizes rotate across eight lengths.

## Trials

* [A 96-byte initial buffer](small.csv) reduced a typical read from 8,376
  to 280 allocated bytes, but increased the full-budget case by 112 bytes.
* [Parsing fields in place](slices.csv) eliminated line and name copies.
  The full-budget case allocated 8,336 bytes against the original 24,792.
* [Lazy storage and direct formatting](lazy.csv) eliminated the EOF buffer
  and reduced outgoing allocation from 324 to 35 bytes on average.
* [The growth boundary](boundaries.csv) showed that a 97-byte extension
  immediately allocated 8,336 bytes in total. [An intermediate capacity](intermediate.csv)
  reduced this to 1,168 bytes. Lines longer than 1,024 bytes now cost an
  extra 1,040 bytes against the preceding trial, while staying below the
  original allocation.

## Final measurements

[Raw paired samples](samples.csv) give the following column medians.

| Workload | Elapsed before | Elapsed after | CPU change | Allocated bytes before → after |
| --- | ---: | ---: | ---: | ---: |
| Content-Length for 168 bytes | 434.63 ns | 207.97 ns | −52.1% | 8,376 → 128 |
| Content-Type and Content-Length | 1,113.86 ns | 856.70 ns | −23.1% | 8,840 → 456 |
| Mixed case, spaces and tabs | 464.80 ns | 239.13 ns | −48.5% | 8,384 → 128 |
| 32 fields | 3.705 µs | 1.687 µs | −54.4% | 11,104 → 128 |
| 96-byte line | 1.110 µs | 0.750 µs | −32.1% | 8,648 → 128 |
| 97-byte line | 1.113 µs | 0.813 µs | −26.5% | 8,648 → 1,168 |
| 1,024-byte line | 6.810 µs | 5.600 µs | −17.9% | 10,504 → 1,168 |
| 1,025-byte line | 6.838 µs | 5.870 µs | −13.5% | 10,504 → 9,376 |
| 8,192-byte header | 50.565 µs | 42.917 µs | −14.9% | 24,792 → 9,376 |
| 8,193-byte header rejected | 49.508 µs | 42.082 µs | −15.1% | 24,784 → 9,360 |
| Truncated CRLF | 255.63 ns | 137.87 ns | −46.1% | 8,208 → 112 |
| Clean EOF | 140.00 ns | 28.20 ns | −79.9% | 8,208 → 0 |
| Framed hover and fixed reply | 1,499.61 ns | 1,172.10 ns | −21.8% | 10,024 → 1,488 |
| Outgoing length | 142.09 ns | 32.94 ns | −76.8% | 324 → 35 |
