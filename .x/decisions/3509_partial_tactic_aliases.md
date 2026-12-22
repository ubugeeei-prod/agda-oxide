# Keep checked arguments of partially applied tactic aliases

A tactic alias can fix the first arguments of a helper. The
additional arguments in its evaluated spine prevented the source
matching in [0932](0932_macro_operands.md), so even the caller's
arguments could disappear from an unreduced quotation.

Follow one closed definition without rewrite rules. Require an exact
match between the combined applications, the value spine and the
target's plain binders before retaining any syntax. Record the fixed
arguments in the empty environment and the caller's operands in their
lexical environment. Preserve the ordinary fallback and capture bound.

Agda 2.8.0 with double checking and all four evaluators distinguish
`id 4` in the alias from `4` at the call site. They accept the
result 12 and reject 22. The previous release withheld the quotation.
Can we also preserve these operands through calls inside the tactic?
The Rewrite tests in standard-library-meta and the propositional
By tests in Equality still encounter withheld reflections.

See the [control measurements](../bench/history/2026_12_22_partial_tactic_aliases/README.md).
