# Recover the universe of a datatype in a function domain

For a bound instance goal on `Pair X Y → Set w` the universe only
exposes the join of three levels. Matching the arrow gives the trial
two actual types, so use the instantiated sort of the completed
datatype to recover the domain level before replaying the join.
Keep the existing non-cumulative guard. An upper bound would not
justify an equality. No candidate or trial assignment survives rollback.

Agda 2.8.0 accepts the independent domain and range levels and rejects
the same-level candidate. Both are covered by the instance tests.
The previous checker rejected both. In Cubical Mini the variadic
closure instance for a function on a sum can now compete with the
fallback. [Measurements and inventory](../bench/history/2026_12_19_datatype_domain_levels/README.md)
include Data.Sum.Base. The nested quantifier in Data.Fin.Interface
still blocks application of the motive.
