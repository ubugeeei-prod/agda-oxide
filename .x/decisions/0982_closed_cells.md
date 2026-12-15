# Constant faces of closed cells

The S³ constructor in Cubical v0.9 has no fields. Its outer faces
are reflexivity paths between reflexivity paths. The ordinary
[rule for higher cells](0979_higher_cells.md) expects fields there.
In Bℤ₂ the square uses a constant side together with an earlier loop.

For a closed constructor, apply each candidate constant path at a
fresh interior coordinate using the path type. Repeat until reaching
a nullary point of this datatype. This computes both a lambda and a
definition by interval clauses. Inspecting only the endpoints would
mistake a loop for a constant path. Retain the independence test for
nested families. On squares also allow an earlier line evaluated at
the coordinate or its complement, with either side constant.

A direct split on such a cell can use the faces checked at declaration
time. On each restricted coordinate run the previously checked branch
for that point or line. For higher cells with fields, keep the
recursive call with the reconstructed arguments. No index unification
or emptiness rule changes.

The local helper in Delooping.Two.Base also needs the enclosing use
to determine the domain in `go : _ → _`. In full cubical mode postpone
the first explicit constructor split with a flexible domain using the
existing local signature retry. The final pass must check every clause,
including coverage and termination, even if the use gives no solution.

Agda 2.8.0 double-checked both reduced [examples](../../agda-oxide/semantics/elab/datatypes/datatypes_test.ml).
Agda and all four agx modes rejected changes to each of the six cube
faces, a wrong square side, a missing clause and two recursive cycles.
Diagnostics differ for the cycles. The original S3.Base and
Delooping.Two.Base check with 10 and 9 definitions respectively.
Agda also accepts a cube over a nonconstant loop. The constant rule
deliberately leaves this case unsupported until we handle general
higher faces.
See the [paired measurements](../bench/history/2026_12_13_closed_cells/README.md).
