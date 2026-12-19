# 2756. Delay a bare overloaded field used as an operand

In the decidable subobject classifier, the first operand of composition
is an overloaded field. Its expected type is still a metavariable.
The following map can determine the function type and the record that
owns the field.

For a bare identifier in a Cubical operand with no written arguments,
use the existing postponed expression when the expected head is flexible.
Replay the identifier under its original scope without operand planning.
A forced retry must resolve a projection and check it at the expected
type. Keep the existing receiver check when the function type is known.

Agda 2.8.0 and Ag2O select the field of the record specified by the
later lambda and reject a Nat receiver. See the
[package check](../bench/history/2026_12_19_cubical_mini_decidable_power/README.md).
