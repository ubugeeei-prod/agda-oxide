# Share open record lines for one conversion

A transport inspects the head of a family at a fresh interval point.
[Field selection](0904_applied_field_transport.md) opens the same line
again before checking a projection. Retain up to four successful record
openings in the evaluator for one call of Unify.equate when paths are
bound. Both transport and projection use the same bounded search. Key
each entry by the physical family and keep its fresh level together
with the result. A hit still checks fuel. The consumer checks the current
head, field, parameter telescope, visibility and dependency on a filler.
No base value, selected field result or equality verdict is memoized.

Restrict this to cached and native modes outside rewriting and operand
capture. The comparison does not change globals. Only the solution
count at entry can hit or publish. Committed solutions advance it.
A nested trial that restores it also restores every solution and
discards speculative metas. Clear all entries on normal or exceptional
exit. Forked checkers start empty. This is local specialization under
Dependent JIT Language Specification v0.1 §§14.5–14.7.

[Tests](../../agda-oxide/semantics/core/unify/unify_test.ml) check identity,
eviction, fork, speculative solution, rollback, failure and exhaustion.
The existing ProjectedTransport model covers the selected field under
its premises. It does not establish the lifetime of these slots.
[Measurements](../bench/history/2026_12_13_cubical_demand/README.md#open-record-lines)
favor four entries with both consumers. Reducing the first opening and
handling the large Algebra.AbGroup.Base case remain open.
