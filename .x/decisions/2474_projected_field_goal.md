# Reflecting a projected constructor field

The constructor signature retains a relation field even when the
instance computes a different datatype. Resolve the projection from
that checked domain just as for a function parameter, without exposing
the unavailable argument list. The constructor parameter count still
selects the field and the resulting proof is checked at the actual index.

Agda 2.8.0 identifies Ord._<_ for the proof passed to qr. A smaller
instance example accepts reflexivity at equal indices and rejects a
successor index in both checkers. Numeric.Nat.Modulo now checks all
21 definitions.

See the [control measurements](../bench/history/2026_12_18_projected_field_goal/README.md).
