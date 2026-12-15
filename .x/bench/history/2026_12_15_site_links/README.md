# Generate the six documentation pages

[Decision 1731](../../../decisions/1731_site_links.md) moves link handling
out of the site builder. Compare the sources at `74311291f` with the split,
using one compiler built from `4cfd3a262`. On a shared Apple M5 Pro with
Node 24.22.2 the [ten alternating pairs](samples.csv) gave these medians.

| Variant | JavaScript bytes | Time (ms) | Process peak RSS (KiB) |
| --- | ---: | ---: | ---: |
| Original | 645,586 | 797.624 | 151,640 |
| Split | 647,350 | 788.339 | 150,176 |

The split emitted 1,764 more bytes, with 834 functions in both versions.
The median paired time difference was −15.720 ms. Five of ten pairs were
faster. This is insufficient evidence of a speedup.

Use the [website rule](../../../../web/docs/dune) to build each variant.

```sh
_build/default/agda-oxide/bin/ag2o.exe build --target js \
  --include lib/agda/prelude --include lib/agda/markdown \
  --export build-encoded --export catalogue-stream \
  -o docs_site.mjs lib/agda/docs_site/docs_site/build.agda
```

In a fresh `node --stack-size=8000` per sample, import the module and
encode all six Markdown files under `web/docs/content` in sorted path order
as in [the docs task](../../../docs/docs_run.ml). Time one
`build_encoded` call using `performance.now()` and record
`process.resourceUsage().maxRSS`. Compare the full encoded output
including the stylesheet and search index. Both outputs were 17,481 bytes
with SHA-256 `d5e4293e7c028187d87d606fc9808675b19f71da54201ecb62658e472f99e892`.
