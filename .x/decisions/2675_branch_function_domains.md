# Learn branch domains before resolving actions

In Cubical Mini, an action can use an ordinary or erased arrow.
With an unknown branch parameter, lookup has to wait in case that
parameter supplies instance fields. Checking the action immediately
then fails because the next binder still depends on its modality.

When both ends of an explicit arrow are unfrozen metavariables in
cubical mode, let a later operand supply the missing information.
Use the existing postponed lambda mechanism for a single untyped
explicit binder whose body has an infix name in scope. For operator
operands also retain a trailing section or a binary operator ending
in a trailing section or lambda. The ordinary checker still resolves
the written operator and checks its arguments on replay. This makes
no assignment to the modality and skips no instance fields.

A wider trial delayed ordinary applications and left a universe
unsolved in the quantified field sort test. The scoped infix check
restores both level orders. Agda 2.8.0 and the release checker agree
on the new branch and section tests, including rejection of Bool
in place of Nat. The instance, expression, head, elaboration,
declaration, metavariable and pattern suites passed. The
[package runs](../bench/history/2026_12_19_cubical_mini_branch_actions/README.md)
cover the nested sum eliminator as well. Qualified actions outside
these forms and other argument orders remain open.
