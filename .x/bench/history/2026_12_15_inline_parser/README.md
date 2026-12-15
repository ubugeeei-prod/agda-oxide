# Compiled Markdown inline parsing

[Decision 1691](../../../decisions/1691_inline_parser.md) separates
emphasis and link handling. The original comes from `3ac36b0e3`.
In the first trial, each of the three modules kept aliases for the
`char` and `at` projections. The final trial opens those two fields
directly and uses a single definition of `html-after`.

| Trial | Rounds | Suite | Before (ms) | After (ms) | Paired change (ms) | Peak RSS before / after (KiB) |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Aliases | 14 | CommonMark | 122.794 | 132.058 | +0.006 | 106,288 / 113,472 |
| Aliases | 14 | GFM | 6.680 | 6.672 | +0.521 | 107,352 / 114,320 |
| Fields | 20 | CommonMark | 153.629 | 151.128 | +0.302 | 104,976 / 108,552 |
| Fields | 20 | GFM | 8.268 | 7.729 | −0.412 | 106,368 / 111,064 |

All entries are medians from the [individual samples](samples.csv).
The final version was faster in 10 CommonMark pairs and 11 GFM pairs.
Neither result establishes a speedup. Peak RSS rose in both trials.
JavaScript grew from 509,004 bytes to 513,222 with aliases and
512,788 with direct access. All HTML matched byte for byte.

## Reproduce

Compile the original and changed `markdown/batch.agda` with the same
Ag2O executable from `4cfd3a262`.

```sh
_build/default/agda-oxide/bin/ag2o.exe build --target js \
  --include lib/agda/prelude --export render-all --export render-all-commonmark \
  -o markdown.mjs lib/agda/markdown/markdown/batch.agda
```

Alternate which module runs first each round. Use a fresh
`node --stack-size=8000` process per variant on a shared Apple M5 Pro
with Node 24.22.2. After importing the module, reproduce the
[fixture runner](../../../fixtures/commonmark/commonmark_test.ml)
inputs and calls. Time `render_all_commonmark` for the NUL-joined
652 CommonMark examples, then `render_all` for 24 GFM examples.
Use `performance.now()` around each render and record
`process.resourceUsage().maxRSS` after it. The first render includes
initialization. Compare output bytes and check the hash each round.

| HTML | Bytes | SHA-256 |
| --- | ---: | --- |
| CommonMark | 29,366 | `75bffd5c78031a8c63447f0ec3ddc69064efc445e75fc85044ea30b3f4471233` |
| GFM | 3,490 | `2ad1c08b37eb22d5dbbf8217998cb16c6676e775e8183cee43565dec09a0a2ff` |
