# HTML character references in compiled Markdown

The data for [decision 1651](../../../decisions/1651_markdown_entities.md)
compares the existing parser at `dfa86e16f` with two ways of splitting the
named references by initial letter. All three builds use the same Ag2O
binary from that commit, an Apple M5 Pro and Node 24.22.2.

| Variant | JS bytes | First batch (ms) | Next 100 (ms) | Peak RSS after 101 (KiB) |
| --- | ---: | ---: | ---: | ---: |
| before | 523,898 | 26.274 | 220.751 | 100,576 |
| helper | 532,494 | 29.212 | 229.726 | 97,552 |
| after | 509,004 | 24.866 | 209.206 | 97,616 |

These are medians of [21 rounds](samples.csv). The helper variant moved
`e n v = n , v` to `markdown.entity_group`. It emitted a longer qualified call
for every entry. The final variant writes each pair directly, saving 14,894
bytes over the original. Paired median differences were −3.180 ms and
−2.797 ms for the first and repeated batches. Repeated batches were faster
in 11 rounds and slower in 10, with a range of −55.612 to +119.374 ms.
The machine was shared and these timings establish no speedup.

## Reproduce

Use the same compiler for the original and changed sources.

```sh
_build/default/agda-oxide/bin/ag2o.exe build --target js \
  --include lib/agda/prelude --export render-all --export render-all-commonmark \
  -o markdown.mjs lib/agda/markdown/markdown/batch.agda
```

Rotate the order `before, helper, after` left by one each round. Start a
fresh `node --stack-size=8000` process per variant. Import the module and
join [six Markdown documents](inputs.json) with NUL before timing.
Use `performance.now()` around the first call to `render_all_commonmark`
and then around a loop of 100 calls on the same string. The first call
includes table initialization. After each interval, hash its last HTML
result and record `process.resourceUsage().maxRSS`. Every checked result
was 518 bytes with SHA-256
`2655ad29031c10909cbeb0f5cdc050d671a4398035b6032833bf13d8f06957b6`.

Separately, take every name in source order and render `&name;` as its
own document, in batches of 25. Join all results with NUL. Before and
after, the SHA-256 of this HTML was
`08bc42579fd634b8c8f0fc304aba7c280270bd47963a7f18ceb4142924a86583`.
