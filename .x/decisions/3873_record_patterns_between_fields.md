# Take records apart in definitions between fields

A definition before the last field of a record may bind variables only, because Agda
turns it into a let in the type of the constructor. A let also accepts a pattern that
only takes records with eta apart, so accept those patterns here too. A pattern of a
datatype is still refused, as in Agda 2.8.0 (`ShouldBeRecordPattern`).

`Graded.Erasure.Consequences.Soundness.Extended-type-theory` defines
`tr-Cons (∇ » Γ)` this way.

[Measurements](../bench/history/2026_12_25_where_block_instances/README.md).
