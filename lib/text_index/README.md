# Text positions

Map immutable source bytes to zero-based UTF-16 positions and back. Store each
line boundary in one word, with scalar-aligned checkpoints every 64 bytes.
Queries use binary search and bounded decoding around a checkpoint instead of
rescanning a long line. `position`, `byte_offset`, and `byte_offset_clamped`
return unboxed results and have checked zero-allocation contracts. `byte_offset_prefix`
resolves a position without building an index. It reads only the budgeted
bytes and returns `None` if the next byte is needed to decide a scalar or
the start after a carriage return.

CR, LF, and CRLF are explicit line endings. A boundary stores twice the
next line start for CR or LF and one less for CRLF. Halving and rounding
up gives the start. Rounding down and subtracting one gives the previous
content end. An extra entry closes the last line at EOF.

Byte positions inside a scalar or line ending clamp backward. `byte_offset`
rejects positions outside a line or splitting a surrogate pair. The language
server uses `byte_offset_clamped` for editor ranges so columns past the end
of a line clamp to that end. Malformed source bytes each occupy one recovery
unit without rewriting the source.

Construction counts line endings with a two-byte word search. The second
pass advances printable ASCII in runs bounded by the next checkpoint. It
decodes each other scalar or line ending at its byte boundary.

Source bytes and line count are bounded. Tests check every byte alignment around
checkpoints, seeded Unicode boundaries against the standard decoder, malformed
bytes, empty lines, and 100,000 allocation-measured round trips. The safe model
proves that offsets and UTF-16 columns are prefix sums, that resuming either
conversion at a checkpoint agrees with walking the whole line, that the two
conversions are inverse on scalar boundaries, that searching encoded boundaries
agrees with searching decoded starts, and that a column inside a surrogate
pair or past the end is rejected. The proofs do not cover the native arrays
or machine integers.
