# Inferring indices before a transport tactic

When a proof supplies both indices of a blocked family, checking that
proof first works for a known witness. A tactic inspecting its own type
needs the opposite order. Let the result comparison constrain the target
and the argument constrain the source before running a direct proof
macro. Supply the partial application at the delayed check, where all
its earlier arguments are available.

In a reduced transport over a case-defined family, Agda 2.8.0 and the
native checker agree on the reflexive case and reject a changed index.
For Numeric.Nat.Properties the hole now has both multiplication operands
at line 83. Quotation of the full goal still needs investigation.

See the [control measurements](../bench/history/2026_12_18_delayed_transport/README.md).
