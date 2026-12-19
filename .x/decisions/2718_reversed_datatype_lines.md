# 2718. Constant lines at closed datatypes

In a reverse step over natural numbers, instance search leaves
`F Γ (~ i) = Nat`. Extend the [constant line rule](2593_reversed_family_applications.md)
to a completed datatype without parameters, indices or eliminations.
Keep the existing requirements on the fresh interval and ordered
prefix. The test checks readback at both endpoints and a fresh point
and rejects reversal of an earlier variable.

Data.Nat.Solver now reaches line 129 from line 48. The proof macro
there still needs the syntax of local definitions under patterns. See the
[control](../bench/history/2026_12_19_reversed_datatype_lines/README.md).
