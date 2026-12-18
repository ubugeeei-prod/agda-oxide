# Refute missing fields at impossible indices

A field of type `Fin zero → Nat` cannot be called. Its domain is
empty even though the datatype has constructors at successor indices.
Inspect the parsed index signature for checked quantities and reuse
the ordinary index equations in the field telescope. Build a split
with one absent branch per constructor only if all are excluded.
Keep the previous refutation of empty records and datatypes. A stuck
equation, an open index or a possible constructor does not suffice.

Agda 2.8.0 and the checker accept omission at zero and require a
definition at a successor, at a variable index and at zero with
`--no-infer-absurd-clauses`. All four cases are in the copattern suite.
The new check concerns direct arguments of a missing field. Nested
indexed fields inside record arguments remain outside it.

[Release checks and measurements](../bench/history/2026_12_19_empty_indexed_fields/README.md)
include the inductive Fin implementation and five literal modules.
