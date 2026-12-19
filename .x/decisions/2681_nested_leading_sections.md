# Delay a leading section nested in a mixfix operand

In a local definition without a signature, the second argument of
`[ _# zero , apply ]` may determine the type of the missing operand.
The first argument is already an operator tree, so the ordinary
expression check for a leading section never runs.

Apply the existing cubical section test at the operand boundary.
Store the resolved tree, preserving the original scope, and let
the standard forced replay check the action. Replay enters without
the operand flag. The new rule cannot postpone itself at that point.

The reduced example now agrees with Agda 2.8.0 on the natural input
and rejection of a Boolean input. Expression, elaboration, head
application, instance, head instance and declaration tests passed.
The [release comparison](../bench/history/2026_12_19_cubical_mini_finite_closure/README.md)
includes the finite successor equivalence. More general mixfix hole
orders remain outside this change.
