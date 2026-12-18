# Recover tactic goals under pattern lambdas and aliases

In Numeric.Nat.GCD.Properties the tactic in the reflexivity
branch at line 168 needs the head of its goal. A pattern lambda
can capture a context and split one more argument without adding
fields. Require that single exposed slot immediately after the
captures. Check the direct clause goal and look through the
lifted telescope. Reuse the datatype head only if it agrees
with the inferred type. Its argument spine remains opaque.

The congruence proof at line 225 needs an operand domain with
an alias from a previous split. Map the alias to the original
rigid slot, preserving the depth of any intervening binders.
Require that slot to denote itself. Keep the conversion check
and withhold domains containing other pattern values.

Agda 2.8.0 and the checker accept a reflexive goal under a
pattern lambda and reject the successor endpoint. They agree
on index one for the earlier field and reject index zero.
All 116 metaprogram cases, the differential check and 24
quotation cases passed. The [package replay](../bench/history/2026_12_19_captured_goals/README.md)
also covers the LCM modules. Numeric.Nat.Pow still needs a
normal form containing an open metavariable.
