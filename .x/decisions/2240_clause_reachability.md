# Check whether a clause can reach its group before expanding it

[Singleton component checks](2239_self_mentioning_singletons.md) look
for a self-reference before running the size-change walk. That first
scan could itself evaluate a large proof hidden in a solved implicit
argument. The 158-line GroupPath prefix then exceeded the default budget.

Share the bounded reachability walk with termination argument analysis.
At the point where component discovery reads a clause, its context
consists of variables. Scan the clause and the solutions it can reach
before substituting and reading back the solutions. If the only reachable
definitions precede the group, unfolding them cannot introduce a member.
Keep the separate search through original instance terms in both cases.

Use the shortcut only for lossy inference with a registered path and
without operand capture or rewriting. A later definition, an unresolved
metavariable or an inconclusive scan takes the ordinary path. No scan
result survives the call. The termination graph and descent checks for
possible recursion are unchanged.

[Measurements and controls](../bench/history/2026_12_16_clause_reachability/README.md)
restore the prefix. The complete coherence proof still costs too much.
No prefix contributes to the Cubical coverage inventory.
