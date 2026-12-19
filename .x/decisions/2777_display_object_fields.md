# 2777. Display an object field through an instance projection

The display forms for initial and terminal objects use a qualified
unapplied projection on the left and a different instance-opened
projection on the right. Parse exactly those names. Verify the
uncopied source projection against its record and require an
unambiguous target with a known field origin and instance receiver.
Reuse the display graph's cycle check before recording the edge.

Agda 2.8.0 and the checker accept the reduced form under -Werror.
An unknown right-hand name and an extra unknown operand stay rejected.
The checker conservatively reports an undecided warning for an
unknown member on the left, where Agda emits a scope warning.
Other display syntax remains outside this rule. See the
[package results](../bench/history/2026_12_19_cubical_mini_initial_terminal/README.md).
