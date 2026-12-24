# Unfold a member type that is expensive to name

[Decision 2963](2963_applied_members.md) writes the member types of a complete
module application with their calls named. That keeps a large computed index
out of many signatures, and seven TypeTopology modules need it.

A name is not always the smaller form. A call keeps every argument, including
those that its value drops. In `Categories/Adjoint/Monadic/Crude`, the members
of `Adjoint (Comparison⁻¹⊣Comparison …)` cost up to 13,356,535 steps each when
named, and the module ran out of steps at 106:47. The most expensive member
costs 5,333,319 steps when unfolded, and the module then passes.
`efa241c99`, which introduced the named form, is the first commit that fails.

`named_type` now tries three readbacks in order.

1. Name the calls within 65,536 steps.
2. Unfold them within 8,388,608 steps.
3. Name them with the remaining budget.

The attempts share the module's budget, and the steps of a dropped attempt stay
spent. Each form reads back to the same value, which the
[specification](../../agda-oxide/semantics/elab/declarations/applied_arguments.agda)
states for the choice. It does not model the evaluator.

Always unfolding is not an option: two of the seven TypeTopology modules then
grow without bound, one of them past 90 GB. Trying the unfolded form first did not
help either, because `Crude` still failed with a limit of 16,777,216 steps.
Limits of 16,384, 65,536 and 262,144 steps for the first attempt all pass `Crude`
and the seven modules.

[Measurements](../bench/history/2026_12_24_costly_member_types/README.md).
