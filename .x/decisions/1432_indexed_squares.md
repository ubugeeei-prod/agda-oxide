# Exclude a square only after proving its index impossible

A nested square can be outside the current fiber of an indexed higher
inductive type. When the ordinary endpoint rules cannot handle a square,
use the existing telescope refinement on its target indices. Only an
Excluded result permits this case to contribute no boundaries. Retain
the unsupported diagnostic for a possible or blocked comparison. Higher
cells and non-indexed types keep the previous behavior.

Agda 2.8.0 --double-check and each Ag2O evaluator agree on the accepted
example, changed endpoint and missing reachable square. Agda reports
coverage on the latter while Ag2O still reports unsupported matching.
The [original module and cost control](../bench/history/2026_12_15_indexed_squares/README.md)
exercise the pinned Cubical revision.
