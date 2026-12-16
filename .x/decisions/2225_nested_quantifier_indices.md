# Expose nested function carriers at written levels

A nested quantifier can introduce an instance before its argument
determines the index. While checking the argument of Σ in
`Σ (Π A B) (λ f → C (f x))`, the application of f requires the
later Π instance. Looking only at earlier receivers misses it.

Extend the [written level search](2170_projected_level_search.md)
when equations are pending. Keep written levels rigid, traverse
obligations once from oldest to newest and restrict retries to relevant
unsolved evidence in this signature that uses those levels. Require a
shared type and environment suffix with the blocked goal. Retry the
equations only after progress. Each witness remains subject to the
ordinary final comparison. Mixed and annotated telescopes remain out
of scope.

[Measurements and controls](../bench/history/2026_12_16_nested_quantifier_indices/README.md)
