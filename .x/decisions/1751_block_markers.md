# Separate Markdown block recognition from transitions

`markdown.block_markers` recognizes ATX headings, thematic breaks,
fences, list markers, footnote labels and HTML block starts and ends.
Keep the existing position, options and references parameters on these
functions. Re-export them from `markdown.block`, which still owns
table rows, line collection, the block state machine and its nesting
fuel. The two files have 225 and 578 lines.

Agda 2.8.0 double-checked `markdown.conformance` under `--safe --without-K`.
Both modules and the conformance examples passed all four Ag2O evaluation
modes. The compiled parser passed both fixture tests and gave identical
HTML on all 652 CommonMark and 24 GFM examples. The [measurements](../bench/history/2026_12_15_block_markers/README.md)
include size, peak process memory and paired timings.
