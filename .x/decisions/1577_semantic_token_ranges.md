# Return semantic tokens for visible ranges

Implement [semantic token ranges](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textDocument_semanticTokens)
with the full request's legend and the current revision's checked classes.
Resolve the ordered UTF-16 endpoints before reading classes. Empty ranges
return immediately. Binary search the lossless token stream for the first
and last covered bytes. Include each overlapping token in full. Split a
multiline token only on the lines the range intersects. Encode the first
position relative to the document origin.

Keep the complete revision's highlights for recovery across edits. Reuse
identical classes and source directly. Classification still consults the
document's highlight list, and markup needs the tag context preceding the
range. Build spelling fallback tables only for names needing them. Stream
the selected roles into the encoder to avoid storing a second full list
and to stop on exhaustion. The serial loop ignores late cancellation
without affecting the next request. It cannot interrupt a request in flight.

The previous 262,144-token cap exceeded the JSON budget. Five numbers per
segment and nine nodes for the response envelope fit 19,998 segments in
100,000 nodes. Reject the next segment before publishing new classes.
Lexical exhaustion also returns a resource error. Tests round-trip the
largest reply and exercise overflow, line endings, markup, split surrogate
pairs, empty ranges and malformed edits.

A framed `ag2o lsp` session at `dfdf8b07c` gave 18 full tokens and
`-32601` for range requests. The replay now matches the overlapping
segments of the original full replies before, during and after a broken
edit. All 1,225 ordered ranges over 49 valid cursor positions from the
multiline comment through EOF also matched the original full reply.
With 20,200 comment lines the full reply still gives `-32001`.
The last two lines give seven checked tokens both before and after an
oversized range request.

## Local measurements

On an Apple M5 Pro with pinned OxCaml 5.4.0+ox, build `ag2o` with one
job at `dfdf8b07c` and again with this change. Run a fresh `ag2o lsp`
process per sample with framed stdin and redirected stdout. Include
initialization, opening a CRLF document, 64 requests, shutdown and exit.
The source starts with `module Selection where` and
`open import Agda.Builtin.Nat`, then 4,096 lines of `-- c`, then
`𝔸 : Nat` and `𝔸 = suc zero` with a final newline.

Old and full request all 4,111 segments. Their outputs agree byte for
byte after initialization. The median elapsed time was 0.15 seconds
for both. Median peak RSS went from 24,281,088 to 23,674,880 bytes.
Range requests cover lines 4,098 and 4,099. All 64 replies matched the
seven corresponding full segments. They perform less work and return less
data. The timer's 0.00 readings are below its resolution.

Samples from `/usr/bin/time -lp` in execution order, after warmup.

| Request | Wall s | User s | Peak RSS bytes | Instructions | Cycles |
| --- | ---: | ---: | ---: | ---: | ---: |
| old | 0.15 | 0.14 | 24231936 | 2262817800 | 441768410 |
| full | 0.15 | 0.14 | 23674880 | 2125014564 | 426006882 |
| range | 0.00 | 0.00 | 11927552 | 63556357 | 19874437 |
| range | 0.00 | 0.00 | 11943936 | 64025478 | 19610713 |
| full | 0.14 | 0.13 | 24051712 | 2126842825 | 450497602 |
| old | 0.15 | 0.15 | 24231936 | 2261524888 | 451274246 |
| old | 0.15 | 0.15 | 24330240 | 2261521860 | 450649381 |
| full | 0.15 | 0.14 | 23609344 | 2123436069 | 425666949 |
| range | 0.00 | 0.00 | 11943936 | 63939250 | 19327542 |
| range | 0.00 | 0.00 | 11927552 | 63779104 | 19023627 |
| full | 0.15 | 0.14 | 23674880 | 2125309184 | 427525320 |
| old | 0.15 | 0.14 | 24281088 | 2262166304 | 435508817 |
| old | 0.15 | 0.14 | 24281088 | 2261556344 | 432872135 |
| full | 0.14 | 0.14 | 23674880 | 2124378822 | 422556344 |
| range | 0.00 | 0.00 | 11993088 | 63559603 | 22623891 |
