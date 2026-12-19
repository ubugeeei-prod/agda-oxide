# 2745. Infer action indices with untyped locals

In Cubical Mini an action can determine the type of the local
variable passed to it. Waiting for all fields of that unknown type
can prevent even exposing the argument binder.

For the cubical common constructor probe, defer field expansion on
a direct flexible local applied only to bare variables. Leave the
instance obligation pending. Its full search still needs the fields
of the inferred type. Projections, nested fields and ordinary
candidate search keep their existing checks.

Agda 2.8.0 and Ag2O accept the action with two inferred domains.
Two distinct witnesses with the same index still leave ambiguous
evidence. Cat.NT now reaches line 167 where the action subject
depends on the family of a later path. See the
[control](../bench/history/2026_12_19_instance_index_locals/README.md).
