# 2743. Infer pointwise levels over frozen predicate domains

A pointwise implication on binary relations needs the level of
the unary predicate after applying the first operand. During instance
search a generalized element type can already be frozen while still
represented by a metavariable. Accept that bare domain under the same
conditions as a bound variable. Use the checked type of the predicate
to read its universe. Keep open domains and applied variables outside
this rule.

Agda 2.8.0 and Ag2O accept the generalized example. Both reject a
successor level demanded for the relation result. Agda reports a
missing instance while Ag2O retains an unsolved constraint. Improving
the latter diagnostic remains open. See the [release checks](../bench/history/2026_12_19_cubical_mini_pointwise_relations/README.md).
