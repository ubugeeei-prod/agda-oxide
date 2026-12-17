# Reflecting the written target of a clause

A tactic at the start of a clause body can receive the exact expected
type of that clause. Check the hole's registered target and environment
by identity before recovering the result of the checked signature.
Use the same substitution and conversion check as for split fields.
Keep goals with unavailable substitutions withheld.

With Agda 2.8.0 a split on natural zero contributes the constructor,
including when the pattern is written 0. A literal in the signature
remains a literal. The addition in `0 + n` stays visible to inferType.
The former refusal test for inspecting a direct Nat hole now checks
that its computation yields 1. Double checking and all four modes
agree on eight probes including a wrong proof and reversed shapes.
The reflection, quotation, expression and unification tests passed
556 cases including the differential check.

See the [control measurements](../bench/history/2026_12_18_clause_goal_reflection/README.md).
