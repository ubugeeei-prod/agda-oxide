# Resolving universe arguments before proof reflection

Transport can infer its carrier from the family and still have a pending
obligation for the level of that carrier. A macro reflecting equality
would see an unresolved argument. Settle pending obligations for the
operand before starting the tactic. Leave blocked equations deferred
and retain the existing exclusions for trials, capture and rewriting.

The same transport test exercises a monomorphic family and one with
two implicit universe levels. Both reject a changed target. The original
Numeric.Nat.Properties now checks all 22 definitions, and a fresh
agda-prelude scan accepts 117 of 139 with no lost files. The next
rejection is in Numeric.Nat.DivMod.

See the [control measurements](../bench/history/2026_12_18_transport_universes/README.md).
