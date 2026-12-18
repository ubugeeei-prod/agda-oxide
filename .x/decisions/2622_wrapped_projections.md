# Recover a projected domain under an arrow wrapper

Agda Prelude's Numeric.Nat.Prime passes a tactic to the final argument
of a negation. The arrow's domain is the last parameter of the wrapper.
The predicate is a record projection, even when its application reduces
to a different type. A tactic can inspect that projection's name.

After verifying the transparent wrapper's binders and body, reuse the
existing projection lookup for the written domain. Keep the arguments
opaque. Agda 2.8.0 and the native regression accept the field name and
reject the reduced equality head. All 118 metaprogram cases and the
reflection differential passed.

The [package checks](../bench/history/2026_12_19_wrapped_projections/README.md)
add Prime and Prime.Properties. Numeric.Nat.Pow still needs a tactic
over an unresolved witness. When can it resume without solving the
witness earlier than Agda would?
