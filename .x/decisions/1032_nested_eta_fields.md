# Nested sibling fields in family inference

QuotientGroup line 59 constrains a section through a record inside
a pair. For an equation like `?m g (g.snd.inv b) = g.snd.op a a`,
the two methods share the outer projection. Inspect one more projection
when both records admit eta expansion. Both projection identifiers must
match the registered fields of defined records with only relevant fields.
The existing requirement for a separate bare record argument still applies.

Count a reference to the parent, the whole record or the same nested
field as a use, including under binders. Keep the original equation for
conversion after pruning. Core controls exercise capture and sibling
identity, and the elaborator checks an inferred section against two
different expected methods. See the [corpus and timing evidence](../bench/history/2026_12_13_nested_eta_fields/README.md).
Deeper projection chains remain outside this change.
