# UTF-8

Decode RFC 3629 scalars into an unboxed product and encode into caller-owned
storage without per-scalar allocation. Validate scalar/range bounds before writes.
Bounds are checked before reading continuation bytes. Malformed input reports
scalar -1 with width one, so syntax storage can preserve and diagnose each byte.
`decode_prefix` reports width zero if the supplied byte window ends before
the decoder can decide between a scalar and malformed input.
The whitespace predicate uses the Unicode White_Space code points.
`prefix_length` gives the longest prefix within a byte limit that does not end
inside a scalar, for bounded diagnostics and protocol messages.

Tests exhaust every valid scalar against the bundled standard encoder, compare
seeded arbitrary byte sequences with its decoder, and reject overlong encodings,
surrogates, truncation, and values outside Unicode. The safe Agda model proves
that full-input decoding consumes at least one byte and stays within the input,
that a decided continuation check remains valid with any suffix,
that the widths of the validation loop tile the input, that decoding inverts
encoding whatever follows, and that each byte of a truncated sequence is
reported separately. It keeps only the class of a byte; payload bits, overlong
forms, surrogates, and range checks are not modelled. This module depends only on the bundled runtime.
