# Recognize Markdown block markers

[Decision 1751](../../../decisions/1751_block_markers.md) separates marker
recognition from the block state machine. Compare `14288cd58` with the
split using the [same fixture procedure](../2026_12_15_inline_parser/README.md#reproduce)
and compiler as the inline split. Both HTML streams were byte-identical,
including their known departures from the specification examples.

| Suite | Before (ms) | After (ms) | Paired difference (ms) | Peak RSS before / after (KiB) |
| --- | ---: | ---: | ---: | ---: |
| CommonMark | 205.383 | 158.315 | −10.620 | 105,464 / 106,344 |
| GFM | 9.624 | 8.212 | +0.423 | 106,664 / 110,448 |

These are medians of [20 alternating pairs](samples.csv) per suite.
CommonMark was faster in 13 pairs and GFM in nine pairs. The machine
was shared. The repeated measurements show higher peak RSS and mixed
timings. The JavaScript grew from 512,788 to 514,069 bytes.
