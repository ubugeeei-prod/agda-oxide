# Preserve completed checks for distinct sibling fields

In the pinned Categories.Diagram.End.Fubini, an ordinary retry at
72:7 checks fields three through five in sequence. The first observed
comparisons took 745,466, 8,357,998 and 6,238,080 steps. Each succeeded
without solving a new meta or advancing the retraction count. Keeping
only one of those three successes would let the next field evict it.

Generalize the two-child model to a membership function for one
parent under a fixed stamp. Adding a completed check records that
child, preserves all previous successes and cannot change the answer
for any distinct child. The proof does not establish validity of an
executable store stamp or its integer encoding.

Upstream Agda verified the specification with --safe --double-check.
The reference checker accepted the 24 definitions. Can the ordinary
field paths share a bounded mask without retaining any term?
