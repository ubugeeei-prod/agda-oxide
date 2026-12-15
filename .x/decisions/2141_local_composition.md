# Check local composition walls and erased copattern fields

In Cubical Mini's `Foundations/Prim/Kan.agda`, the lower endpoint of
`hcomp-unique` compares walls `u j` and a partial union taking the value
`u i0` at `j = i0` and `u j` at `φ = i1`. Their common extent is the
single variable `φ`. Comparing walls without restricting that variable
gets stuck at 89:3.

Extend [composition comparison](1034_circle_composition.md) to a bare
local carrier and one variable extent shared by both sides. The two
variables must be distinct and in scope. A solved metavariable can expose
the carrier. Compare the level, carrier and extent as before. Check both
systems at a fresh point with the common variable set to the upper
endpoint, then compare the bases. Keep flexible systems whole. General
applied carriers retain ordinary spine comparison to bound nested work.

The next failure was at 121:29. The copattern `uncongPᴱ p .erased i`
defines an erased field and its body may read `p i .erased`. Give the
field helper the quantity of its projection. Use the existing scoped
compile-time mode for that helper's clauses, restoring the enclosing
mode before processing any sibling. The body still needs a term of
the declared type. This is independent of field irrelevance.

The [wall model](../../agda-oxide/semantics/core/unify/unify_projected_systems.agda)
allows a change outside the selected face while retaining every value
on it. The [copattern model](../../agda-oxide/semantics/elab/clauses/copatterns.agda)
separates hidden and visible helpers and proves independence of the
visible result. The executable tests cover actual quantities and the
production checker. Whether larger extents can be handled without
repeated readback remains open.

[Original file, controls and cost](../bench/history/2026_12_16_local_composition/README.md)
