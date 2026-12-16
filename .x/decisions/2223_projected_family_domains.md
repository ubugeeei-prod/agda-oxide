# Recover the universe of a projected family domain

In Cubical Mini's Σ-contract-snd the type of B mentions an
implicit domain. The domain may already be solved to an instance
projection when generalization freezes its level. The instance becomes
available later and exposes an equality between two distinct frozen
levels.

For closed signatures read the projected sort from the instance goal
and equate it with the assigned domain's sort before generalization.
Require a relevant receiver in the same signature, an unfrozen inferred
level and a projection as the first elimination. Exclude written levels,
cumulativity, rewriting and captured operands. The search obligation
and the original type check both remain. Open sections need a separate
scope argument.

[Measurements and controls](../bench/history/2026_12_16_projected_family_domains/README.md)
