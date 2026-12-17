# Preserving macros across module application

A module application creates a specialized copy of a definition. Copy its
macro registration alongside the existing scope attributes, so application
elaborates the macro's arguments and runs its tactic on the expected type.

A public open of a module applied to 3 now solves a Nat goal with 3.
Demanding 4 still fails, and an explicit type error propagates. Agda 2.8.0
with double checking and all four evaluators agree on the three outcomes.
The reflection, quotation, expression, unification, applied module and
declaration suites passed 677 cases including their differential checks.

See the [control measurements](../bench/history/2026_12_18_applied_macros/README.md).
