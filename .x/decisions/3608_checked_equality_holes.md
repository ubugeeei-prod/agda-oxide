# Preserve checked equality endpoints for fresh macro holes

The by tactic recurses on arguments by building a fresh equality
from two visible endpoints. Inferring its type from the evaluated
value loses the original syntax. Retain the domain checked for
`checkType unknown` in the original context with an ordered spine of
relevant, unerased variables. Use the existing local-hole argument
and context checks. Skip speculative calls, rewriting, restricted
reduction, reordered and generated scopes.

When the level is an unsolved meta, settle ordinary obligations so
the checked carrier can determine its universe. Instantiate only
solved metas. The reflection path still requires the original hole,
an unsolved goal and conversion against the actual inferred type.
Unrepresentable terms remain withheld.

The reproducer drops both hidden arguments and inspects the new
goal. Agda 2.8.0 with double checking and all four release evaluators
retain the written sum, reject a bare left variable and cannot prove
the successor equal to the variable. The pinned Propositional file
passes examples three through nine and now stops at 160:18 on the
type of a lambda argument. No file is credited.

See the [control measurements](../bench/history/2026_12_22_checked_equality_holes/README.md).
