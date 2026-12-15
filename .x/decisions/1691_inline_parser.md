# Group inline parsing by operation

Keep the scanner and public entry points in `markdown.inline`. Delegate
piece collection and delimiter matching to `markdown.inline_emphasis`.
Keep the input searches, destinations, labels, reference definitions,
autolinks and HTML recognition in `markdown.inline_links`. Preserve
the public constructors, search functions and the original fuel and
depth limits.

Use the two `Located` projections directly. The private destination
helper no longer takes a list of pieces that it always ignored, so
the link parser is independent of the emphasis parser. The scanner
specifies the source-position type for pieces and reference targets.

Agda 2.8.0 double-checked `markdown.conformance` under `--safe --without-K`.
The scanner, both helpers and the conformance examples passed all four
Ag2O evaluation modes. The compiled parser retained the existing
CommonMark and GFM snapshot. All 676 examples produced byte-identical
HTML to the original. The [measurements](../bench/history/2026_12_15_inline_parser/README.md)
record larger JavaScript and higher process memory alongside timings.
