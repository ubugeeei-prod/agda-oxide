# Preserve projection syntax through a with-clause ellipsis

Agda 2.8.0 compares the origins of the parent and child projection
patterns in `strip` in `Agda/TypeChecking/With.hs` (issue 1963).
The child can change a prefix projection to a postfix one or the
reverse. A child that inherits its parent through `...` copies the
projection syntax.

Use the parsed clauses to mark each bar that introduces a pattern
after an ellipsis or separates the parent's scrutinees. This also
covers direct members of record modules. The existing byte table and
token scan suffice. Looking back across trivia visits only adjacent
runs before distinct expressions.

Keep the fatal warning refusal if any bar remains unclassified, if
none are classified or if the source also uses `rewrite`. One explicit
child in a different clause group must still trigger the refusal.
This leaves matching explicitly spelled projections as future work.

[Verification](../bench/history/2026_12_16_inherited_projections/README.md)
covers the two mismatch directions and a type error in an inherited
clause.
