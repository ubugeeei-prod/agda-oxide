# Keep link resolution with its proof

Move paths, classification, rewriting and the proof for each document
node to `markdown.site_links`. Re-export all existing public names in
`markdown.site`. The 490-line site builder keeps page generation, the
theme, the search index, `links-resolve` and `navigation-resolves`.
The 416-line link module keeps the original `Good` judgment and
constructors. No implementation or proof body changed.

Agda 2.8.0 double-checked `markdown.site_cases` with its imports under
`--safe --without-K`. Both site modules, the examples and the consuming
`docs_site.build` passed all four Ag2O evaluation modes. The compiled
[documentation build](../bench/history/2026_12_15_site_links/README.md)
produced identical bytes for the six pages, CSS and search index.
