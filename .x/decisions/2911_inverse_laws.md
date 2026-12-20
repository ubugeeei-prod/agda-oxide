# 2911. Check the forward map before its inverse laws

A section only constrains the forward map on the image of the inverse.
Solving it from that observation can make a valid retraction fail. In
ordinary mode recognize the explicit inverse and two laws mentioning
both maps, with a result indexed by the hidden forward map. Let the
expected two-field eta record constrain that map first. Cap the two
occurrence scans at 1,024 steps together. Leave the original order in
place when the scan runs out.

Both laws still go through ordinary argument checking. The regression
exercises a dependent pair and rejects an incorrect endpoint in either
law. The focused suites passed 704 cases and the boundary audit passed.
Can the same dependency rule handle records with more laws? See the
[measurements](../bench/history/2026_12_21_inverse_laws/README.md).
