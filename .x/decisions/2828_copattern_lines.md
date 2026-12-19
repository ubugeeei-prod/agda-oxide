# 2828. Preserve the declared endpoints of inferred record paths

In CupProductTensor at 236 the second field of a path splits on a
natural number. For a variable index, expansion by record eta exposes
a field call that cannot reduce even after substitution at an interval
endpoint. Inferring a path from that pair lost the declared boundaries.

When matching a flexible path application with an expanded record,
first try the original rigidly blocked call. Recover the path
eliminator from its own declared type for eta records too. The existing
trial checks both endpoints, replays the equation on the generic
point for a reconstructed eliminator and rolls back on failure.
Keep the previous constructor trial as a fallback in either direction.

The regression compares two lines with the same endpoints and distinct
interiors. Requiring reflexive equality between those lines fails.
An unspecified proof still leaves an unsolved metavariable. The full
module now exhausts its resource budget, so its coverage remains open. See the
[control](../bench/history/2026_12_20_cubical_copattern_lines/README.md).
