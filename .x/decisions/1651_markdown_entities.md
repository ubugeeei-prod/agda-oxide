# Separate the HTML reference table from lookup

The 2,233 lines of `markdown.entities` mixed lookup code and the
semicolon-terminated names recognized by CommonMark. Keep `named` and its
case-sensitive search in that module. Store the groups with uppercase
initials together and divide the lowercase groups at k/l and r/s.
Each range accepts the next as its tail, preserving the original list
structure without traversing a prefix to append it. The longest source
has 639 lines.

The names and values are still those copied from ox-content's
`crates/ox_content_parser/src/parser/inline/entities.txt`, based on the
[WHATWG named references](https://html.spec.whatwg.org/entities.json).
All 2,125 pairs and the order and keys of their 52 groups matched the
original source. Writing the pairs directly kept the generated JavaScript
smaller than retaining a helper for each entry. The
[compiled renderer measurements](../bench/history/2026_12_15_markdown_entities/README.md)
include every name and mixed documents with links, raw HTML and escapes.

Keep the ampersand example and check a two-character expansion, the
last name and an unknown spelling by reduction. Agda 2.8.0 double-checked
`markdown.conformance` with its imports under `--safe --without-K`.
All 24 Markdown modules passed Ag2O in reference, cached, native and
projection modes. The compiled CommonMark and GFM suites retained the
existing snapshot, including its known differences.
