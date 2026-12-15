# Publish strict allocation guarantees for snapshot access

Give `Source.bytes` and `Source.length` the same `zero_alloc strict`
contract as `Source.of_string`. Both are total operations on an immutable
snapshot. The indexed operation `Source.byte` can reject an invalid offset
and keeps its existing contract.

At `f74e60b09`, the [allocation test](../../lib/text_source/allocation_test.ml)
with the new strict caller failed to compile at both accessor calls.
Compiling a separate client with OxCaml 5.4.0-ox9 and
`-opaque -g -O3 -zero-alloc-check all` reproduced the diagnostic
`called function may allocate on a path to exceptional return`. With the
implementation hidden, the caller needs the guarantee in the interface.
Both clients now pass without an assumption or inlining.

The test wraps a 256-byte string, checks that the accessor returns the
same storage and sums the reported lengths. With the original interface
and a relaxed caller, then with the strict contract on both sides,
100,000 calls returned 25,600,000 and allocated 80 bytes per batch including
the counters. The existing comparison control also stayed at 80 bytes.
The arm64 `__TEXT,__text` dumps of `source.o` were identical. This change
improves what separately compiled callers can verify. It makes no claim
about timing on other targets.
