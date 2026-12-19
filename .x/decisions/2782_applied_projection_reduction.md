# 2782. Reduction of applied projections

The automation deriving a level for a monotone map asks reduce to
identify a field applied to two arguments. Even with the original syntax
withheld, a projection on a rigid local stays stuck at that projection.
Its arguments need not be in normal form.

Walk back through the applications to the projection. Recover the
field's actual telescope from the receiver's type and the eliminations
through the field. Use the existing opaque argument representation
for the receiver and the arguments that follow it. This preserves
visibility and dependent domains without presenting readback as
written syntax. Keep the restrictions on rewrite rules and excluded
definitions.

A macro on a parameterized record extracts the visible operand after a
hidden one. Agda 2.8.0 and the release checker accept the equality with
the visible operand and reject it when the macro returns the hidden
operand. The next open case involves selecting a function action on a
component of a pair during generalization. See the
[control](../bench/history/2026_12_19_applied_projection_reduction/README.md).
