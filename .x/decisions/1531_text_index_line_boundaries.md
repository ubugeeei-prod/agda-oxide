# Store each text index line boundary once

At `5d7bcf076`, building an index for 999,999 LF bytes took 16,250,160
managed bytes including counters. The existing limit admits one million
lines. A start and a content end per line accounted for most of the cost.

Store the content end and the following start in one word. Their difference
is one for LF or CR and two for CRLF. Adding the offsets and one yields
twice the start for a single byte and twice the start minus one for CRLF.
Zero opens the first line. A final entry at twice the source length plus
two closes the last line without a branch. Reserve its array slot before
counting. Even at `Sys.max_string_length`, doubling the length plus one
fits in an OCaml integer.

The forward search compares encoded boundaries with twice the byte offset.
Skip the known first match in both searches. The
[measurements](../bench/history/2026_12_15_line_boundaries/README.md)
include slower alternatives and the cost of reusing an index.

[The model](../../lib/text_index/index.agda) proves the two decoding rules,
the equivalence of the search comparisons and the result of starting the
line search at one. Native tests independently check both ends of each
short line and bound allocation at the default line limit. The API and
prefix lookup are unchanged. Effects on editor latency remain unmeasured.
