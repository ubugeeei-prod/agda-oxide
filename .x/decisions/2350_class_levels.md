# 2350. Infer a class level before candidate trials

In ZCohomology.Groups.Prelims, repeated numeral trials spend the
module budget reading back postponed equations about paths. The
older metavariable each trial assigns is the level of Number applied
to Nat. Nat's declared sort determines that level before search.

Use the declared telescope of a fully applied two-parameter class
whose second domain is exactly Set at its first level. Require a
closed datatype with a constant universe level and an unfrozen level
goal. Try the level equation before candidate collection when cubical
equations are pending. Skip cumulativity, operand capture and rewriting.
Keep all candidate comparisons, ambiguity checks, blocker discovery
and declaration settlement. Retrying every pending equation after each
instance instead exhausted the budget in conversion.

The [scaling and Cubical checks](../bench/history/2026_12_17_class_levels/README.md)
cover the timing and memory tradeoffs. A 64-literal example now fits
8,000 steps. The preceding build failed that regression. Each evaluator
succeeds at 6,269 and reports resource exhaustion at 6,268. All reject
a natural in the final Boolean position, as does Agda 2.8.0. All 3,127
focused cases passed. Prelims still hits the default limit later in
path comparison, so this change adds no coverage claim.
