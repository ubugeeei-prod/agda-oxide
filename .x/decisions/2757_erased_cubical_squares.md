# 2757. Admit fixed squares in erased cubical mode

Extend the [line rule](2140_erased_cubical_lines.md) to a path between
two path fields. Require both corners to be fields and the inner path
type to be independent of the first coordinate. Reuse the direct line
check at the second coordinate, including the original datatype and
parameter checks. Reject a further dimension or indexed target here.
Keep [provider and quantity checks](2143_erased_cubical_splits.md)
when splitting. The existing face checker handles both coordinates.

Agda 2.8.0 and the release checker compute all four boundaries and reject
the wrong edge. Omitting the square clause fails coverage. Supplying
a constant Boolean at the square fails because it does not agree with
the recursive call on an arbitrary edge. Both the set truncation and
set quotient eliminators pass. See the [control](../bench/history/2026_12_19_cubical_mini_erased_squares/README.md).
