# 2705. Projecting from a family application

A tactic reduces a carrier projection and then infers the type of
its receiver. For a local family applied to an argument, exposing a
normalized argument can change the syntax visible to the tactic.

Recover the receiver type through the rigid spine. Preserve the field
and its binders, and carry the receiver as a typed withheld term.
A bare variable still has its original index. The existing checks for
rewrites and excluded definitions continue to apply.

Agda 2.8.0 and the checker recover the index 7 from the projection
of a family at 7 and reject a proof identifying that index with 8. See the
[control](../bench/history/2026_12_19_projected_families/README.md).
