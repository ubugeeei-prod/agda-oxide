# Preserve erasure on constrained operands

When a later motive can determine an earlier argument, the application
checker creates a typed placeholder and checks the written operand
after planning the rest of the application. Both steps previously ran
at the surrounding quantity even if the function erased its argument.
That rejected a valid erased index at either step.

Keep the binder's erasure in the operand plan and enter its quantity
for both placeholder creation and replay. The dedicated transport rule
only handles runtime motives. Its placeholder stays at runtime.

The reduced Equality example tests both a written variable and an index
inferred from the motive. Agda 2.8 and the updated checker accept both
in an erased slot and reject both in a runtime slot. The pinned module
`Erased/Level-1` moves from the rejected solution at 3030:100 to a
different unsolved argument at 3042:104. No path is credited yet.

See the [control measurements](../bench/history/2026_12_21_erased_operand_plan/README.md).
