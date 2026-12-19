# 2848. Wait for a substitution endpoint before reflecting a path

In Cubical.Algebra.CommAlgebra.Quotient.Base the proof supplied
to subst inspects the expected path. The section giving the
predicate still has outstanding constraints. A later argument
can determine the right endpoint, as in the new nested example
where a second argument fixes the index shared with the first.

Keep the original tree of a direct applied macro in a Cubical
operand when the right endpoint is still flexible. Replay it
with the saved scope and instances, through ordinary checking
outside operand scheduling. A forced retry still runs the macro
and checks its result. Leave bare macros, trials, capture and
rewriting alone.

The reduced case failed with withheld reflection before the
change. Agda 2.8.0 and all four release modes now accept it
and reject the conflicting index. ZariskiLattice.Base still
has a flexible proof type and receives no credit. See the
[control](../bench/history/2026_12_20_cubical_substitution_endpoint/README.md).
