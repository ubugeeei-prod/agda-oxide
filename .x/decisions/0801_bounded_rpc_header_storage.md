# Allocate JSON-RPC line storage on demand

The CLI calls `Json_rpc.read_length` for each incoming frame. The reader
allocated all 8 KiB of allowed header storage even at clean EOF, copied
each line, then copied and normalized its name and copied its value.
Typical frames need only a short decimal Content-Length field.

Use a fresh line buffer per frame and overwrite it between fields.
Allocate the first 96 bytes only when field data arrives. Grow at most
twice, to 1,024 and 8,192 bytes. The intermediate step avoids an 8 KiB
allocation for a 97-byte line. Very long lines pay for another copy
compared with a single growth step. Nothing is retained across frames.

Every byte read, including both CR and LF, still counts against the
shared 8,192-byte budget. Complete a line before checking the field
count and its colon. Compare field names in place, always stopping at the
first colon. Trim only spaces and tabs around the decimal digits since
the line reader already rejects other control bytes. Keep the overflow
guard before multiplication. Only Content-Type needs a separate value
string for its existing parameter parser. A duplicate field fails before
parsing the duplicate's value.

For an outgoing header, count decimal digits after the limit checks, then
write them backwards into the final private buffer. Its size is bounded
by the decimal width of a nonnegative machine integer plus 20 fixed bytes.
Publish only the finished string.

[Paired measurements](../bench/history/2026_12_12_rpc_headers/README.md)
include a framed hover request, both storage transitions and the full
header budget. Tests cover stale bytes, partial terminators, empty input
and all decimal widths. The byte reader remains caller-supplied. The
effect on a live editor with channel I/O remains open.
