# Recheck the terms of safe specifications

Agda 2.8.0 does not enable `--double-check` by default. Request its
internal checker for each colocated specification. Share one invocation
between the proof runner and the positive and negative controls so
their safety, include and rechecking flags stay aligned. The include
directory is the directory of the source even for a temporary control.

The argument vector is part of the proof cache key. An old result
without the flag cannot satisfy a new invocation. A test checks that
the uncached run passes all five flags for both input files. The same
test exercises incremental reuse and invalidation after an edit.

At 63d61ae6 with this change, an uncached run passed all 138 specifications
with the pinned Agda checker. The controls accepted six originals and
rejected all 16 altered proofs with the expected diagnostics. This covers
the checked terms of the specifications. Native implementation refinement
remains open. Real package comparisons keep their own library flags.
In particular, the [Cubical endpoint discrepancy](0705_square_endpoint_oracle.md)
is still visible separately.
