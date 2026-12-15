# Recognizing homogeneous identity families

Compare `51eda6bee` with the split recognizer on macOS arm64, pinned
OxCaml 5.4.0-ox9, Dune dev build with `-O3 -zero-alloc-check all`.
Run eight alternating pairs, original first for odd pairs.
[Raw samples](samples.csv) list the original then the split for each pair.

Reuse one Term state with zero steps. Install the two types from the
homogeneous identity test once per sample, warm up with 10,000 calls,
collect the major heap and count successful calls to Eval.identity_family
over 2,000,000 iterations. Vary only the global at the result head, the
relevance of the last constructor binder or the presence of the family's
level binder. Check that only the valid input succeeds. Time with Sys.time
and measure the allocation difference with Gc.allocated_bytes. Both
versions include the same 80 bytes of measurement overhead per loop.

| Input | Median paired CPU change | Bytes before | Bytes after |
| --- | ---: | ---: | ---: |
| Homogeneous identity | −16.07% | 336,000,080 | 80 |
| Unrelated global at the constructor result | +37.84% | 80 | 80 |
| Irrelevant constructor argument | −35.16% | 336,000,080 | 80 |
| Missing level | −5.18% | 80 | 80 |

The unrelated head miss rose from 19.9 to 27.5 ns per call at the
median. It reaches the four-argument view and checks all seven binders.
The old predicate rejected the head before checking relevance. Keeping
each relevance test beside its domain removes the temporary list.

For the whole process including validation, macOS `/usr/bin/time -l`
reported a median paired instruction change of −1.68% and a peak
footprint change of −75.68%. These figures describe repeated recognizer
calls in isolation.
