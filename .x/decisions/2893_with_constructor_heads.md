# 2893. Check constructor patterns in repeated with clauses

Cubical Mini's list filters split an explicit argument into a constructor
application and omit hidden arguments of the parent. Another filter
starts a second group of with clauses after the first one. The unmarked
bars caused the warning scan to flag an unrelated projection at 123:51.

Keep the scan anchored at the signed prefix. For the extra case, compare
explicit arity after dropping brace arguments from both sides. Require
plain identifiers on the parent and only identifiers, wildcards or
parenthesized applications of identifiers on the child. These cannot
introduce a projection. Retain the separate forced-argument rule.
A new parent starts its own comparison. A changed head or extra projection
still leaves the warning undecided. The elaborator checks all patterns.

The native regression includes changed heads in each position. The
adjacent Agda example checks both valid clause groups with warning
errors enabled. Can the repeated scan eventually use resolved projection
identities for mixfix heads? See the
[measurements](../bench/history/2026_12_20_with_constructor_heads/README.md).
