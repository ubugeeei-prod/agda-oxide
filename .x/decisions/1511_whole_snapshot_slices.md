# Copy whole snapshot slices

[`Source.slice`](../../lib/text_source/source.mli) promises a copy for every
valid range. On OxCaml 5.4.0-ox9, `String.sub` returns its input when the
range covers the whole string. The previous content oracle used the same
operation and could not detect this alias. A physical identity check failed
on the original implementation at `5022dd6e2`.

Use `Bytes.sub_string` after the existing range check. The temporary
`Bytes.unsafe_of_string` view is read only, never retained or mutated.
The returned string owns exactly the selected bytes. Callers that want
the original string can still use `Source.bytes`.

## Verification

The new case checks whole snapshots of 0, 1 and 256 bytes, including all byte
values. Extreme signed offsets and lengths must return `None`. The seven
source cases pass and 100,000 borrowed comparisons still allocate 80 bytes
in total, including the counters. Upstream Agda 2.8.0 with double checking
and all four Ag2O evaluation modes accept the sequence model. Storage identity
is an executable check. The model does not establish it or exercise the
`Too_large` branch.

## Cost of a copy

On an Apple M5 Pro with `-O3 -zero-alloc-check all`, use the
[`source_copy` workload](../bench/workloads.ml) pattern with four 32-byte
selections at offsets 1–4 or four whole strings. Compare each result with
the expected bytes. Half differ at the last byte. Check identity separately.
After two warmups, alternate the order for six samples of two million calls
each. Every checksum was 1,000,000. The table reports process CPU time
because concurrent builds made wall time noisy. Allocation excludes 80
bytes of counter overhead per sample.

| Range | Implementation | Bytes/call | CPU ns/call, in sample order |
| --- | --- | ---: | --- |
| Partial | Original | 64 | 18.167, 18.248, 17.365, 17.497, 17.887, 18.056 |
| Partial | Allocate and blit | 64 | 18.637, 18.993, 19.167, 19.468, 19.324, 18.792 |
| Partial | `Bytes.sub_string` | 64 | 17.120, 17.493, 17.699, 17.927, 18.070, 17.812 |
| Whole | Original, aliased | 16 | 8.669, 8.958, 9.279, 8.685, 8.991, 8.673 |
| Whole | Original plus caller copy | 80 | 20.513, 20.775, 19.647, 19.949, 19.682, 20.039 |
| Whole | Allocate and blit | 64 | 18.860, 18.732, 18.964, 18.825, 19.216, 18.622 |
| Whole | `Bytes.sub_string` | 64 | 17.331, 17.661, 17.863, 17.625, 18.103, 18.232 |

Whole slices now pay for one copy. Restoring ownership in a wrapper around
the old result also incurred a second option allocation. Among the two
single-copy implementations, `Bytes.sub_string` used less CPU time in this
trial. The effect on larger whole snapshots remains unmeasured.
