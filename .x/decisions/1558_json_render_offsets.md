# Locate malformed UTF-8 in rendered JSON keys and values

`Json.render` reported byte zero for every malformed string. A nested
message containing `name` followed by a stray continuation byte therefore
pointed to the `n`. The regression test failed with `expected 4, got 0` on
`19627c030`.

Report the start of the first malformed sequence in the original key
or value. Callers can inspect those bytes even when the writer has
produced no output. Escaping and the size of earlier fields do not
affect the offset. Parsing still uses document offsets.

Use [the UTF-8 validator's prefix length](0907_validated_text.md) directly
in the size pass. This keeps the [existing error order](0767_json_render_size.md)
without another scan. Validate a reached string before charging its
opening quote. An earlier exhausted budget still stops traversal.

In a `publishDiagnostics` notification, a truncated `F0 90` after 55
message bytes now reports 55. The JSON before that string occupied 206
bytes. Both versions reported exhaustion at limits 0–205 and malformed
UTF-8 at 206–275. The [paired measurements](../bench/history/2026_12_15_json_render_offsets/README.md)
cover valid messages, allocations and resource limits. The JSON model
does not establish byte-level error locations. A path to the offending
field remains outside the diagnostic contract.
